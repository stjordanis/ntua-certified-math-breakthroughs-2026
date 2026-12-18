#!/usr/bin/env julia
# Independent zero-float verifier (Engine 2: pure Base Julia, 0 using/import) for WR #86 (C_102a UB).
# Certifies C_102a = phi_cong(T) <= 99999999841/100000000000 = 1 - 1.59e-9
#   < 19999999975115181/20000000000000000 = 0.99999999875575905 (PR #1057, 1.28x larger void)
#   < 99999999915790828/100000000000000000 = 0.99999999915790828 ([Xia2026], main, 1.89x larger void).
# UNCONDITIONAL = false (imports MIT-licensed [Xia2026] continuous 3D Fubini edge-charging
# reduction and spherical-shell wedge/cap relaxation framework; upstream_bridge is canonically
# SHA-256 pinned and verified).
# Zero floats, zero BigFloat, zero @assert, zero using/import.

const MAX_JSON_DEPTH = 128
const MAX_INT_DIGITS = 2000
const MAX_RAT_LEN = 4096

const PINNED_SOTA_SHA256 = "2a64516cdb3056be4e6b5c0cdb2573ff1301d8de063d86b7f221dba82675db22"
const PINNED_BRIDGE_SHA256 = "7f2d48a4b9d378280c3bc1738a23ad8b43b5736e570743c374ee9a55e48eb6ef"

const SCALE_BITS = 54
const ONE = Int64(1) << 54
const HALF = ONE >> 1
const QUARTER = ONE >> 2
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
        if p.i + 3 <= p.n && p.bytes[p.i] == 0x74 && p.bytes[p.i+1] == 0x72 && p.bytes[p.i+2] == 0x75 && p.bytes[p.i+3] == 0x65
            p.i += 4
            return true
        end
        fail("JSON invalid literal")
    elseif b == 0x66
        if p.i + 4 <= p.n && p.bytes[p.i] == 0x66 && p.bytes[p.i+1] == 0x61 && p.bytes[p.i+2] == 0x6c && p.bytes[p.i+3] == 0x73 && p.bytes[p.i+4] == 0x65
            p.i += 5
            return false
        end
        fail("JSON invalid literal")
    elseif b == 0x6e
        if p.i + 3 <= p.n && p.bytes[p.i] == 0x6e && p.bytes[p.i+1] == 0x75 && p.bytes[p.i+2] == 0x6c && p.bytes[p.i+3] == 0x6c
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
            continue
        else
            fail("JSON expected ',' or ']'")
        end
    end
end

function parse_object!(p::StrictJsonParser, depth::Int)::Dict{String,Any}
    p.i += 1
    skip_ws!(p)
    obj = Dict{String,Any}()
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
            continue
        else
            fail("JSON expected ',' or '}'")
        end
    end
end

function strict_json_loads(bytes::Vector{UInt8})::Any
    s = String(copy(bytes))
    if !isvalid(s)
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
            if idx > 1
                write(io, ',')
            end
            write(io, canonical_json_str(k))
            write(io, ':')
            write(io, canonical_json_str(obj[k]))
        end
        write(io, '}')
        return String(take!(io))
    elseif obj isa Vector
        io = IOBuffer()
        write(io, '[')
        for (idx, x) in enumerate(obj)
            if idx > 1
                write(io, ',')
            end
            write(io, canonical_json_str(x))
        end
        write(io, ']')
        return String(take!(io))
    elseif obj isa String
        io = IOBuffer()
        write(io, '"')
        for ch in obj
            cp = UInt32(ch)
            if ch == '"'; write(io, "\\\"")
            elseif ch == '\\'; write(io, "\\\\")
            elseif ch == '\b'; write(io, "\\b")
            elseif ch == '\f'; write(io, "\\f")
            elseif ch == '\n'; write(io, "\\n")
            elseif ch == '\r'; write(io, "\\r")
            elseif ch == '\t'; write(io, "\\t")
            elseif cp < 0x20
                write(io, "\\u" * lpad(string(cp, base=16), 4, '0'))
            else
                write(io, ch)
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
    if !(obj isa Dict)
        fail(ctx * ": expected JSON object")
    end
    if !haskey(obj, key)
        fail(ctx * ": missing required key " * key)
    end
    return obj[key]
end

function parse_bounded_int(val, lo::Int, hi::Int, label::String)::Int
    if (val isa Bool) || !(val isa Integer)
        fail(label * ": expected raw JSON integer")
    end
    bval = BigInt(val)
    if bval < BigInt(lo) || bval > BigInt(hi)
        fail(label * ": integer out of bounds")
    end
    return Int(bval)
end

function parse_strict_uint_str(s, label::String, allow_zero::Bool)::BigInt
    if !(s isa String)
        fail(label * ": expected unsigned integer string")
    end
    cu = codeunits(s)
    len = length(cu)
    if len == 0 || len > MAX_INT_DIGITS
        fail(label * ": invalid digit length")
    end
    for i in 1:len
        b = cu[i]
        if b < 0x30 || b > 0x39
            fail(label * ": non-ASCII or non-digit characters")
        end
    end
    if len > 1 && cu[1] == 0x30
        fail(label * ": leading zero forbidden")
    end
    v = parse(BigInt, s)
    if !allow_zero && v == 0
        fail(label * ": zero forbidden")
    end
    return v
end

function parse_rat(val, label::String)::Rational{BigInt}
    if !(val isa String)
        fail(label * ": expected exact rational string 'p/q'")
    end
    if ncodeunits(val) == 0 || ncodeunits(val) > MAX_RAT_LEN
        fail(label * ": rational string length out of bounds")
    end
    ps = split(val, '/')
    if length(ps) != 2
        fail(label * ": malformed rational string")
    end
    num_s = String(ps[1])
    den_s = String(ps[2])
    neg = false
    if !isempty(num_s) && codeunit(num_s, 1) == 0x2d
        neg = true
        num_s = num_s[2:end]
    end
    num = parse_strict_uint_str(num_s, label * ".num", !neg)
    den = parse_strict_uint_str(den_s, label * ".den", false)
    return (neg ? -num : num) // den
end

# ---------------------------------------------------------------------------
# Pure-Integer Fixed-Point Interval + Transcendental Engine (SCALE_BITS = 54)
# ---------------------------------------------------------------------------
@inline function check_i64(x::Int128)::Int64
    if x < -LIM128 || x > LIM128
        fail("fixed-point overflow")
    end
    return Int64(x)
end

@inline function check_i64(x::BigInt)::Int64
    if x < BigInt(-LIM) || x > BigInt(LIM)
        fail("fixed-point overflow")
    end
    return Int64(x)
end

@inline check_i64(x::Int64)::Int64 = (x < -LIM || x > LIM) ? fail("fixed-point overflow") : x
@inline shl_i64(x::Int64, k::Int)::Int64 = check_i64(Int128(x) << k)
@inline mulc_i64(c::Int64, x::Int64)::Int64 = check_i64(Int128(c) * Int128(x))
@inline add_i64(a::Int64, b::Int64)::Int64 = check_i64(Int128(a) + Int128(b))
@inline sub_i64(a::Int64, b::Int64)::Int64 = check_i64(Int128(a) - Int128(b))

@inline fl54(x::Int128)::Int64 = check_i64(x >> 54)
@inline ce54(x::Int128)::Int64 = check_i64(-((-x) >> 54))

@inline mul_dn(a::Int64, b::Int64)::Int64 = fl54(Int128(a) * Int128(b))
@inline mul_up(a::Int64, b::Int64)::Int64 = ce54(Int128(a) * Int128(b))

@inline function div_dn(a::Int64, b::Int64)::Int64
    require(b != 0, "division by zero")
    num = Int128(a) << 54
    den = Int128(b)
    if den < 0
        num = -num
        den = -den
    end
    return check_i64(fld(num, den))
end

@inline function div_up(a::Int64, b::Int64)::Int64
    require(b != 0, "division by zero")
    num = Int128(a) << 54
    den = Int128(b)
    if den < 0
        num = -num
        den = -den
    end
    return check_i64(-fld(-num, den))
end

@inline function mul_div_dn(a::Int64, b::Int64, c::Int64)::Int64
    require(a >= 0 && b >= 0 && c > 0, "mul_div_dn domain")
    return check_i64(fld(Int128(a) * Int128(b), Int128(c)))
end

@inline function mul_div_up(a::Int64, b::Int64, c::Int64)::Int64
    require(a >= 0 && b >= 0 && c > 0, "mul_div_up domain")
    cc = Int128(c)
    return check_i64(fld(Int128(a) * Int128(b) + cc - Int128(1), cc))
end

@inline function lin_lo(base::Int64, span::Int64, i::Int, N::Int)::Int64
    return check_i64(Int128(base) + fld(Int128(span) * Int128(i), Int128(N)))
end

@inline function lin_hi(base::Int64, span::Int64, i::Int, N::Int)::Int64
    return check_i64(Int128(base) - fld(-Int128(span) * Int128(i), Int128(N)))
end

@inline function sqrt_dn(a::Int64)::Int64
    if a <= 0
        return Int64(0)
    end
    x = UInt128(a) << 54
    r = isqrt(x)
    require(r * r <= x && x < (r + UInt128(1)) * (r + UInt128(1)), "isqrt postcondition failed")
    return check_i64(Int128(r))
end

@inline function sqrt_up(a::Int64)::Int64
    if a <= 0
        return Int64(0)
    end
    x = UInt128(a) << 54
    r = isqrt(x)
    if r * r < x
        r += UInt128(1)
    end
    require(r * r >= x, "isqrt ceil postcondition failed")
    return check_i64(Int128(r))
end

function iv_from_rat(r::Rational{BigInt})::Tuple{Int64,Int64}
    num = BigInt(numerator(r)) << 54
    den = BigInt(denominator(r))
    return (check_i64(fld(num, den)), check_i64(-fld(-num, den)))
end

@inline iv_add(a::Tuple{Int64,Int64}, b::Tuple{Int64,Int64})::Tuple{Int64,Int64} =
    (check_i64(Int128(a[1]) + Int128(b[1])), check_i64(Int128(a[2]) + Int128(b[2])))

@inline iv_sub(a::Tuple{Int64,Int64}, b::Tuple{Int64,Int64})::Tuple{Int64,Int64} =
    (check_i64(Int128(a[1]) - Int128(b[2])), check_i64(Int128(a[2]) - Int128(b[1])))

@inline function iv_mul(a::Tuple{Int64,Int64}, b::Tuple{Int64,Int64})::Tuple{Int64,Int64}
    al, ah = Int128(a[1]), Int128(a[2])
    bl, bh = Int128(b[1]), Int128(b[2])
    p1 = al * bl; p2 = al * bh; p3 = ah * bl; p4 = ah * bh
    mn = p1 < p2 ? p1 : p2
    if p3 < mn; mn = p3; end
    if p4 < mn; mn = p4; end
    mx = p1 > p2 ? p1 : p2
    if p3 > mx; mx = p3; end
    if p4 > mx; mx = p4; end
    return (fl54(mn), ce54(mx))
end

@inline function iv_sqr(a::Tuple{Int64,Int64})::Tuple{Int64,Int64}
    al, ah = Int128(a[1]), Int128(a[2])
    if al <= 0 && 0 <= ah
        p1 = al * al; p2 = ah * ah
        return (Int64(0), ce54(p1 >= p2 ? p1 : p2))
    end
    p1 = al * al; p2 = ah * ah
    if p1 <= p2
        l = fl54(p1)
        return (l < 0 ? Int64(0) : l, ce54(p2))
    end
    l = fl54(p2)
    return (l < 0 ? Int64(0) : l, ce54(p1))
end

@inline function iv_div(a::Tuple{Int64,Int64}, b::Tuple{Int64,Int64})::Tuple{Int64,Int64}
    al, ah = a[1], a[2]
    bl, bh = b[1], b[2]
    require(bl > 0 || bh < 0, "interval division by zero")
    l1 = div_dn(al, bl); l2 = div_dn(al, bh); l3 = div_dn(ah, bl); l4 = div_dn(ah, bh)
    h1 = div_up(al, bl); h2 = div_up(al, bh); h3 = div_up(ah, bl); h4 = div_up(ah, bh)
    return (min(l1, l2, l3, l4), max(h1, h2, h3, h4))
end

@inline iv_sqrt(a::Tuple{Int64,Int64})::Tuple{Int64,Int64} =
    (a[1] > 0 ? sqrt_dn(a[1]) : Int64(0), a[2] > 0 ? sqrt_up(a[2]) : Int64(0))

# First-principles Machin exact rational pi -> SCALE_BITS=54 enclosure
function _atan_recip_rat(m::Int, terms::Int)::Tuple{Rational{BigInt},Rational{BigInt}}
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
    return (s, s + BigInt(1) // (BigInt(2 * terms + 1) * p))
end

function _compute_pi_iv()::Tuple{Int64,Int64}
    a5_lo, a5_hi = _atan_recip_rat(5, 26)
    a239_lo, a239_hi = _atan_recip_rat(239, 10)
    pi_lo_r = BigInt(16) * a5_lo - BigInt(4) * a239_hi
    pi_hi_r = BigInt(16) * a5_hi - BigInt(4) * a239_lo
    return (iv_from_rat(pi_lo_r)[1], iv_from_rat(pi_hi_r)[2])
end

const IV_PI = _compute_pi_iv()
const IV_HALF_PI = (IV_PI[1] >> 1, (IV_PI[2] + Int64(1)) >> 1)
const IV_2PI = (shl_i64(IV_PI[1], 1), shl_i64(IV_PI[2], 1))
const IV_4PI = (shl_i64(IV_PI[1], 2), shl_i64(IV_PI[2], 2))
const IV_3Q = (mulc_i64(Int64(3), ONE >> 2), mulc_i64(Int64(3), ONE >> 2))

function atan_nonneg_pt(x_raw::Int64)::Tuple{Int64,Int64}
    if x_raw <= 0
        return (Int64(0), Int64(0))
    end
    if x_raw > ONE
        inv_lo = div_dn(ONE, x_raw)
        inv_hi = div_up(ONE, x_raw)
        a_lo = atan_nonneg_pt(inv_lo)[1]
        a_hi = atan_nonneg_pt(inv_hi)[2]
        return (IV_HALF_PI[1] - a_hi, IV_HALF_PI[2] - a_lo)
    end
    ul = x_raw
    uh = x_raw
    for _ in 1:2
        sl = sqrt_dn(ONE + Int64((Int128(ul) * Int128(ul)) >> 54))
        sh = sqrt_up(ONE + Int64(-((-(Int128(uh) * Int128(uh))) >> 54)))
        nl = div_dn(ul, ONE + sh)
        nh = div_up(uh, ONE + sl)
        ul = nl
        uh = nh
    end
    u2l = Int64((Int128(ul) * Int128(ul)) >> 54)
    u2h = Int64(-((-(Int128(uh) * Int128(uh))) >> 54))
    tl = ul
    th = uh
    al = ul
    ah = uh
    for k in 1:9
        tl = Int64((Int128(tl) * Int128(u2l)) >> 54)
        th = Int64(-((-(Int128(th) * Int128(u2h))) >> 54))
        d = Int64(2 * k + 1)
        ql = fld(tl, d)
        qh = -fld(-th, d)
        if (k & 1) == 1
            al -= qh
            ah -= ql
        else
            al += ql
            ah += qh
        end
    end
    rem_hi = fld(Int64(-((-(Int128(th) * Int128(u2h))) >> 54)), Int64(21)) + Int64(1)
    return (shl_i64(al, 2), shl_i64(add_i64(ah, rem_hi), 2))
end

@inline function iv_atan_nonneg(a::Tuple{Int64,Int64})::Tuple{Int64,Int64}
    lo = a[1] > 0 ? atan_nonneg_pt(a[1])[1] : Int64(0)
    hi = a[2] > 0 ? atan_nonneg_pt(a[2])[2] : Int64(0)
    return (lo, hi)
end

function acos_pt(x_raw::Int64)::Tuple{Int64,Int64}
    if x_raw >= ONE
        return (Int64(0), Int64(0))
    end
    if x_raw <= -ONE
        return IV_PI
    end
    if x_raw < 0
        pos = acos_pt(-x_raw)
        return iv_sub(IV_PI, pos)
    end
    sq = Int128(x_raw) * Int128(x_raw)
    omx2_lo = ONE - ce54(sq)
    omx2_hi = ONE - fl54(sq)
    if omx2_lo < 0
        omx2_lo = Int64(0)
    end
    num_lo = sqrt_dn(omx2_lo)
    num_hi = sqrt_up(omx2_hi)
    den = ONE + x_raw
    t_lo = div_dn(num_lo, den)
    t_hi = div_up(num_hi, den)
    a_lo = atan_nonneg_pt(t_lo)[1]
    a_hi = atan_nonneg_pt(t_hi)[2]
    lo = shl_i64(a_lo, 1)
    hi = shl_i64(a_hi, 1)
    if lo < 0
        lo = Int64(0)
    end
    if hi > IV_PI[2]
        hi = IV_PI[2]
    end
    return (lo, hi)
end

@inline function iv_acos(a::Tuple{Int64,Int64})::Tuple{Int64,Int64}
    cl = a[1] < -ONE ? -ONE : (a[1] > ONE ? ONE : a[1])
    ch = a[2] < -ONE ? -ONE : (a[2] > ONE ? ONE : a[2])
    return (acos_pt(ch)[1], acos_pt(cl)[2])
end

const COS_FACT = Int64[1, 2, 24, 720, 40320, 3628800, 479001600, 87178291200]
const FACT_16 = Int64(20922789888000)

function cos_0_halfpi_pt(x_raw::Int64)::Tuple{Int64,Int64}
    if x_raw <= 0
        return (ONE, ONE)
    end
    y_lo = x_raw >> 2
    y_hi = (x_raw + Int64(3)) >> 2
    y2 = iv_sqr((y_lo, y_hi))
    p = (ONE, ONE)
    acc = (ONE, ONE)
    for k in 1:7
        p = iv_mul(p, y2)
        f = COS_FACT[k + 1]
        q = (fld(p[1], f), -fld(-p[2], f))
        if (k & 1) == 1
            acc = iv_sub(acc, q)
        else
            acc = iv_add(acc, q)
        end
    end
    p16_hi = ce54(Int128(p[2]) * Int128(y2[2]))
    rem_hi = fld(p16_hi, FACT_16) + Int64(1)
    c = (acc[1], check_i64(Int128(acc[2]) + Int128(rem_hi)))
    for _ in 1:2
        c2 = iv_sqr(c)
        c = (sub_i64(shl_i64(c2[1], 1), ONE), sub_i64(shl_i64(c2[2], 1), ONE))
    end
    lo = c[1] < -ONE ? -ONE : c[1]
    hi = c[2] > ONE ? ONE : c[2]
    return (lo, hi)
end

function iv_cos_0_pi(a::Tuple{Int64,Int64})::Tuple{Int64,Int64}
    require(a[1] >= 0 && a[2] <= IV_PI[2] + ONE, "cos argument out of [0, pi]")
    function pt(x::Int64)::Tuple{Int64,Int64}
        if x <= 0
            return (ONE, ONE)
        elseif x >= IV_PI[2]
            return (-ONE, -ONE)
        elseif x <= IV_HALF_PI[1]
            return cos_0_halfpi_pt(x)
        elseif x >= IV_HALF_PI[2]
            d = iv_sub(IV_PI, (x, x))
            if d[1] < 0
                d = (Int64(0), d[2])
            end
            c_lo = cos_0_halfpi_pt(d[2])[1]
            c_hi = cos_0_halfpi_pt(d[1])[2]
            return (-c_hi, -c_lo)
        else
            return (-abs(x - IV_HALF_PI[1]) - Int64(4), abs(IV_HALF_PI[2] - x) + Int64(4))
        end
    end
    lo = pt(a[2])[1]
    hi = pt(a[1])[2]
    return (lo >= -ONE ? lo : -ONE, hi <= ONE ? hi : ONE)
end

const IV_COS = (div_dn(ONE, mulc_i64(Int64(3), ONE)), div_up(ONE, mulc_i64(Int64(3), ONE)))
const IV_SIN = iv_div(iv_sqrt((mulc_i64(Int64(8), ONE), mulc_i64(Int64(8), ONE))), (mulc_i64(Int64(3), ONE), mulc_i64(Int64(3), ONE)))
const IV_THETA = iv_acos(IV_COS)
const IV_ALPHA = iv_div(IV_THETA, IV_2PI)
const IV_PSI = iv_sub(IV_PI, IV_THETA)
const IV_LIM2C = iv_sub(IV_PI, (IV_THETA[1] >> 1, (IV_THETA[2] + Int64(1)) >> 1))
const IV_2PI_M_PSI = iv_sub(IV_2PI, IV_PSI)

# ---------------------------------------------------------------------------
# Spherical Cap & Dihedral Wedge Exact Outward-Rounded Area/Volume Oracles
# ---------------------------------------------------------------------------
@inline function iv_Acap_pt(d_raw::Int64)::Tuple{Int64,Int64}
    if d_raw >= ONE
        return (Int64(0), Int64(0))
    elseif d_raw <= -ONE
        return (ONE, ONE)
    end
    v = ONE - d_raw
    return (v >> 1, (v + Int64(1)) >> 1)
end

@inline function iv_Vcap_pt(d_raw::Int64)::Tuple{Int64,Int64}
    if d_raw >= ONE
        return (Int64(0), Int64(0))
    elseif d_raw <= -ONE
        return (ONE, ONE)
    end
    d2 = iv_sqr((d_raw, d_raw))
    d3 = iv_mul((d_raw, d_raw), d2)
    num_lo = check_i64(Int128(2) * Int128(ONE) - Int128(3) * Int128(d_raw) + Int128(d3[1]))
    num_hi = check_i64(Int128(2) * Int128(ONE) - Int128(3) * Int128(d_raw) + Int128(d3[2]))
    lo = num_lo >> 2
    hi = (num_hi + Int64(3)) >> 2
    return (lo < 0 ? Int64(0) : lo, hi > ONE ? ONE : hi)
end

function iv_AV_wedge_point(d1_raw::Int64, d2_raw::Int64)::Tuple{Tuple{Int64,Int64},Tuple{Int64,Int64}}
    if d1_raw >= ONE || d2_raw >= ONE
        return ((Int64(0), Int64(0)), (Int64(0), Int64(0)))
    elseif d1_raw <= -ONE && d2_raw <= -ONE
        return ((ONE, ONE), (ONE, ONE))
    elseif d1_raw <= -ONE
        return (iv_Acap_pt(d2_raw), iv_Vcap_pt(d2_raw))
    elseif d2_raw <= -ONE
        return (iv_Acap_pt(d1_raw), iv_Vcap_pt(d1_raw))
    end
    d1 = (d1_raw, d1_raw)
    d2 = (d2_raw, d2_raw)
    a1 = acos_pt(d1_raw)
    a2 = acos_pt(d2_raw)
    sum_a = (a1[1] + a2[1], a1[2] + a2[2])
    diff12 = (a1[1] - a2[2], a1[2] - a2[1])
    diff21 = (a2[1] - a1[2], a2[2] - a1[1])

    if sum_a[2] <= IV_PSI[1]
        return ((Int64(0), Int64(0)), (Int64(0), Int64(0)))
    elseif diff12[1] >= IV_PSI[2]
        return (iv_Acap_pt(d2_raw), iv_Vcap_pt(d2_raw))
    elseif diff21[1] >= IV_PSI[2]
        return (iv_Acap_pt(d1_raw), iv_Vcap_pt(d1_raw))
    elseif sum_a[1] >= IV_2PI_M_PSI[2]
        ac1 = iv_Acap_pt(d1_raw); ac2 = iv_Acap_pt(d2_raw)
        vc1 = iv_Vcap_pt(d1_raw); vc2 = iv_Vcap_pt(d2_raw)
        ao = (max(Int64(0), ac1[1] + ac2[1] - ONE), min(ONE, ac1[2] + ac2[2] - ONE))
        vo = (max(Int64(0), vc1[1] + vc2[1] - ONE), min(ONE, vc1[2] + vc2[2] - ONE))
        return ((ao[1], max(ao[1], ao[2])), (vo[1], max(vo[1], vo[2])))
    end

    xe1 = iv_div(iv_add(d2, iv_mul(d1, IV_COS)), IV_SIN)
    xe2 = iv_div(iv_add(d1, iv_mul(d2, IV_COS)), IV_SIN)
    om1 = iv_sub((ONE, ONE), iv_sqr(d1))
    om2 = iv_sub((ONE, ONE), iv_sqr(d2))
    R1 = iv_sqrt(om1); R2 = iv_sqrt(om2)
    re2 = iv_add(iv_sqr(d1), iv_sqr(xe1))
    ze = iv_sqrt(iv_sub((ONE, ONE), re2))

    eps_r = ONE >> 38
    if R1[1] <= eps_r || R2[1] <= eps_r
        ac1 = iv_Acap_pt(d1_raw); ac2 = iv_Acap_pt(d2_raw)
        vc1 = iv_Vcap_pt(d1_raw); vc2 = iv_Vcap_pt(d2_raw)
        return ((max(Int64(0), ac1[1] + ac2[1] - ONE), min(ac1[2], ac2[2])),
                (max(Int64(0), vc1[1] + vc2[1] - ONE), min(vc1[2], vc2[2])))
    end

    ang1 = iv_acos(iv_div(xe1, R1))
    ang2 = iv_acos(iv_div(xe2, R2))
    phic = iv_acos(iv_div(iv_add(IV_COS, iv_mul(d1, d2)), iv_mul(R1, R2)))

    t_p = (shl_i64(phic[1], 1), shl_i64(phic[2], 1))
    u1a1 = iv_mul(d1, ang1)
    u2a2 = iv_mul(d2, ang2)
    sig = iv_sub(iv_sub(t_p, (shl_i64(u1a1[1], 1), shl_i64(u1a1[2], 1))), (shl_i64(u2a2[1], 1), shl_i64(u2a2[2], 1)))
    F1 = iv_sub(iv_mul(om1, ang1), iv_mul(xe1, ze))
    F2 = iv_sub(iv_mul(om2, ang2), iv_mul(xe2, ze))
    A_iv = iv_div(sig, IV_4PI)
    V_iv = iv_div(iv_sub(iv_sub(sig, iv_mul(d1, F1)), iv_mul(d2, F2)), IV_4PI)
    A_out = (max(Int64(0), A_iv[1]), min(ONE, max(Int64(0), A_iv[2])))
    V_out = (max(Int64(0), V_iv[1]), min(ONE, max(Int64(0), V_iv[2])))
    if A_out[1] > A_out[2]; A_out = (A_out[2], A_out[2]); end
    if V_out[1] > V_out[2]; V_out = (V_out[2], V_out[2]); end

    if sum_a[1] <= IV_PSI[2] || diff12[2] >= IV_PSI[1] || diff21[2] >= IV_PSI[1] || sum_a[2] >= IV_2PI_M_PSI[1]
        if sum_a[1] <= IV_PSI[2]
            A_out = (Int64(0), A_out[2]); V_out = (Int64(0), V_out[2])
        end
        if diff12[2] >= IV_PSI[1]
            ac2 = iv_Acap_pt(d2_raw); vc2 = iv_Vcap_pt(d2_raw)
            A_out = (min(A_out[1], ac2[1]), max(A_out[2], ac2[2]))
            V_out = (min(V_out[1], vc2[1]), max(V_out[2], vc2[2]))
        end
        if diff21[2] >= IV_PSI[1]
            ac1 = iv_Acap_pt(d1_raw); vc1 = iv_Vcap_pt(d1_raw)
            A_out = (min(A_out[1], ac1[1]), max(A_out[2], ac1[2]))
            V_out = (min(V_out[1], vc1[1]), max(V_out[2], vc1[2]))
        end
        if sum_a[2] >= IV_2PI_M_PSI[1]
            ac1 = iv_Acap_pt(d1_raw); ac2 = iv_Acap_pt(d2_raw)
            vc1 = iv_Vcap_pt(d1_raw); vc2 = iv_Vcap_pt(d2_raw)
            al = max(Int64(0), ac1[1] + ac2[1] - ONE); ah = min(ONE, ac1[2] + ac2[2] - ONE)
            vl = max(Int64(0), vc1[1] + vc2[1] - ONE); vh = min(ONE, vc1[2] + vc2[2] - ONE)
            A_out = (min(A_out[1], al), max(A_out[2], ah))
            V_out = (min(V_out[1], vl), max(V_out[2], vh))
        end
    end
    return (A_out, V_out)
end

@inline V_wedge_box_hi(dlo::Int64, shi::Int64)::Int64 = iv_AV_wedge_point(dlo, -shi)[2][2]
@inline A_wedge_box_lo(dhi::Int64, slo::Int64, rho_raw::Int64)::Int64 =
    iv_AV_wedge_point(div_up(dhi, rho_raw), div_up(-slo, rho_raw))[1][1]

@inline function V_cap_hi(dc_lo::Int64)::Int64
    if dc_lo >= ONE
        return Int64(0)
    elseif dc_lo <= 0
        return HALF
    end
    return iv_Vcap_pt(dc_lo)[2]
end

# ---------------------------------------------------------------------------
# Theorem A: Continuous Fubini Edge-Charging (pure integer SCALE_BITS=54)
# ---------------------------------------------------------------------------
const IV_SIN_PA = iv_div((ONE, ONE), iv_sqrt((mulc_i64(Int64(3), ONE), mulc_i64(Int64(3), ONE))))
const IV_COS_PA = iv_sqrt((div_dn(mulc_i64(Int64(2), ONE), mulc_i64(Int64(3), ONE)), div_up(mulc_i64(Int64(2), ONE), mulc_i64(Int64(3), ONE))))
const IV_TAN_PA = iv_div((ONE, ONE), iv_sqrt((mulc_i64(Int64(2), ONE), mulc_i64(Int64(2), ONE))))

function iv_atan_ratio(num::Tuple{Int64,Int64}, den::Tuple{Int64,Int64})::Tuple{Int64,Int64}
    require(num[1] >= 0 && den[1] > 0, "atan_ratio domain")
    function pt_lo(n_v::Int64, d_v::Int64)::Int64
        if n_v <= 0; return Int64(0); end
        if n_v <= d_v; return atan_nonneg_pt(div_dn(n_v, d_v))[1]; end
        return max(Int64(0), IV_HALF_PI[1] - atan_nonneg_pt(div_up(d_v, n_v))[2])
    end
    function pt_hi(n_v::Int64, d_v::Int64)::Int64
        if n_v <= 0; return Int64(0); end
        if n_v <= d_v; return atan_nonneg_pt(div_up(n_v, d_v))[2]; end
        return IV_HALF_PI[2] - atan_nonneg_pt(div_dn(d_v, n_v))[1]
    end
    return (pt_lo(num[1], den[2]), pt_hi(num[2], den[1]))
end

function iv_a_min_pt(x_raw::Int64)::Tuple{Int64,Int64}
    if x_raw <= 0
        return IV_ALPHA
    elseif x_raw >= ONE
        return (Int64(0), Int64(0))
    end
    ix = (x_raw, x_raw)
    s = iv_sqrt(iv_sub((ONE, ONE), iv_sqr(ix)))
    beta = iv_mul((shl_i64(x_raw, 1), shl_i64(x_raw, 1)), iv_mul(IV_SIN_PA, iv_atan_ratio(s, iv_mul(ix, IV_COS_PA))))
    th_a = iv_atan_nonneg(iv_mul(IV_TAN_PA, s))
    th = (shl_i64(th_a[1], 1), shl_i64(th_a[2], 1))
    num = iv_sub((shl_i64(th[1], 1), shl_i64(th[2], 1)), (shl_i64(beta[1], 1), shl_i64(beta[2], 1)))
    res = iv_div(num, IV_4PI)
    return (max(Int64(0), res[1]), res[2])
end

@inline iv_a_min(r::Tuple{Int64,Int64})::Tuple{Int64,Int64} = (iv_a_min_pt(r[2])[1], iv_a_min_pt(r[1])[2])

function certify_max_chord_per_area(r_in_hi::Int64, r_out_lo::Int64, N::Int)::Int64
    mx = Int64(0)
    for i in 0:(N - 1)
        h0 = i == 0 ? Int64(0) : lin_lo(Int64(0), r_in_hi, i, N)
        h1 = (i + 1 == N) ? r_in_hi : lin_hi(Int64(0), r_in_hi, i + 1, N)
        rad2 = iv_sub(iv_sqr((r_in_hi, r_in_hi)), iv_sqr((h0, h0)))
        sq = iv_sqrt(rad2)
        num = (shl_i64(sq[1], 1), shl_i64(sq[2], 1))
        den = iv_a_min((div_dn(h1, r_out_lo), div_up(h1, r_out_lo)))
        require(den[1] > 0, "chord-per-area denominator <= 0")
        hi = iv_div(num, den)[2]
        if hi > mx
            mx = hi
        end
    end
    return mx
end

function certify_theorem_A(ta_cfg)::Int64
    d_r = parse_rat(get_req(ta_cfg, "d", "theorem_a"), "theorem_a.d")
    rv_r = parse_rat(get_req(ta_cfg, "rv", "theorem_a"), "theorem_a.rv")
    g5_r = parse_rat(get_req(ta_cfg, "g5", "theorem_a"), "theorem_a.g5")
    n_bins = parse_bounded_int(get_req(ta_cfg, "chord_n_bins", "theorem_a"), 64, 8192, "theorem_a.chord_n_bins")
    tgt_cg = parse_rat(get_req(ta_cfg, "target_c_global_lb", "theorem_a"), "theorem_a.target_c_global_lb")

    require(BigInt(0) // BigInt(1) < BigInt(2) * rv_r && BigInt(2) * rv_r < d_r && d_r < BigInt(1) // BigInt(2),
            "Theorem A geometry 0 < 2*Rv < d < 1/2 failed")
    iv_d = iv_from_rat(d_r)
    iv_rv = iv_from_rat(rv_r)
    iv_g5 = iv_from_rat(g5_r)

    iv_Rbig = iv_sub(iv_mul(IV_COS_PA, iv_d), iv_rv)
    require(iv_Rbig[1] > iv_rv[2], "Theorem A Rbig <= Rv")
    chk_g5 = iv_add(IV_ALPHA, iv_mul((mulc_i64(Int64(5), ONE), mulc_i64(Int64(5), ONE)), iv_a_min(iv_g5)))
    require(chk_g5[1] > ONE, "Theorem A alpha + 5*a_min(g5) <= 1")

    iv_omega0 = iv_div(iv_sub((mulc_i64(Int64(3), IV_THETA[1]), mulc_i64(Int64(3), IV_THETA[2])), IV_PI), IV_4PI)
    m_v_hi = certify_max_chord_per_area(iv_rv[2], iv_Rbig[1], n_bins)
    loss_per_v = iv_mul(iv_sub((ONE, ONE), iv_omega0), (m_v_hi, m_v_hi))
    six_term = iv_mul((mulc_i64(Int64(6), ONE), mulc_i64(Int64(6), ONE)), iv_sub((ONE, ONE), (shl_i64(iv_d[1], 1), shl_i64(iv_d[2], 1))))
    L_good = iv_sub(six_term, (shl_i64(loss_per_v[1], 2), shl_i64(loss_per_v[2], 2)))
    require(L_good[1] > 0, "Theorem A L_good <= 0")

    sq2_div3 = iv_div(iv_sqrt((mulc_i64(Int64(2), ONE), mulc_i64(Int64(2), ONE))), (mulc_i64(Int64(3), ONE), mulc_i64(Int64(3), ONE)))
    iv_Rprime = iv_mul(sq2_div3, iv_rv)
    iv_rho = iv_mul(iv_g5, iv_Rprime)
    iv_Rx = iv_mul(sq2_div3, iv_sub(iv_rv, iv_rho))
    require(iv_Rx[1] > iv_rho[2], "Theorem A Rx <= rho")
    m_rho_hi = certify_max_chord_per_area(iv_rho[2], iv_Rx[1], n_bins)

    v_t = iv_div(iv_sqrt((mulc_i64(Int64(2), ONE), mulc_i64(Int64(2), ONE))), (mulc_i64(Int64(12), ONE), mulc_i64(Int64(12), ONE)))
    v_ball = iv_mul(iv_div(IV_4PI, (mulc_i64(Int64(3), ONE), mulc_i64(Int64(3), ONE))), iv_mul(iv_rho, iv_sqr(iv_rho)))
    C_glob = iv_div(iv_mul(L_good, v_ball), iv_mul((m_rho_hi, m_rho_hi), v_t))
    require(BigInt(C_glob[1]) // BigInt(ONE) >= tgt_cg, "Theorem A C_global below target")
    return C_glob[1]
end

# ---------------------------------------------------------------------------
# Cap Packing Upper Bounds + Theorem B & Theorem C1 (2D B&B)
# ---------------------------------------------------------------------------
function caps_upper_greedy(c_caps::Int, S_rem_hi::Int64, A_max_hi::Int64)::Int64
    if c_caps == 0 || S_rem_hi <= 0 || A_max_hi <= 0
        return Int64(0)
    end
    if A_max_hi > HALF
        A_max_hi = HALF
    end
    slope_hi = sub_i64(mulc_i64(Int64(3), A_max_hi), shl_i64(mul_dn(A_max_hi, A_max_hi), 1))
    lin_bound = mul_up(S_rem_hi, slope_hi)
    if c_caps == 1
        A1 = S_rem_hi < A_max_hi ? S_rem_hi : A_max_hi
        d1_lo = sub_i64(ONE, shl_i64(A1, 1))
        if d1_lo < 0; d1_lo = Int64(0); end
        vc = V_cap_hi(d1_lo)
        return lin_bound < vc ? lin_bound : vc
    end
    if Int128(S_rem_hi) < Int128(100000) * Int128(A_max_hi)
        q = fld(S_rem_hi, A_max_hi)
        if c_caps > 0 && q >= c_caps
            dA_lo = sub_i64(ONE, shl_i64(A_max_hi, 1))
            if dA_lo < 0; dA_lo = Int64(0); end
            b = check_i64(Int128(c_caps) * Int128(V_cap_hi(dA_lo)))
            return lin_bound < b ? lin_bound : b
        end
        r_hi = check_i64(Int128(S_rem_hi) - Int128(q) * Int128(A_max_hi))
        if r_hi < 0; r_hi = Int64(0); end
        if r_hi <= A_max_hi
            dA_lo = sub_i64(ONE, shl_i64(A_max_hi, 1))
            if dA_lo < 0; dA_lo = Int64(0); end
            vA = V_cap_hi(dA_lo)
            dr_lo = sub_i64(ONE, shl_i64(r_hi, 1))
            if dr_lo < 0; dr_lo = Int64(0); end
            vr = r_hi > 0 ? V_cap_hi(dr_lo) : Int64(0)
            b = check_i64(Int128(q) * Int128(vA) + Int128(vr))
            return lin_bound < b ? lin_bound : b
        end
    end
    return lin_bound
end

function caps_upper_tight(c_caps::Int, S_rem_hi::Int64, A_max_hi::Int64, NB::Int)::Int64
    g = caps_upper_greedy(c_caps, S_rem_hi, A_max_hi)
    if c_caps == 0 || c_caps == 1 || S_rem_hi <= A_max_hi
        return g
    end
    top = A_max_hi < S_rem_hi ? A_max_hi : S_rem_hi
    best = Int64(0)
    for b in 0:(NB - 1)
        A1_lo = b == 0 ? Int64(0) : lin_lo(Int64(0), top, b, NB)
        A1_hi = (b + 1 == NB) ? top : lin_hi(Int64(0), top, b + 1, NB)
        d1_lo = sub_i64(ONE, shl_i64(A1_hi, 1))
        if d1_lo < 0; d1_lo = Int64(0); end
        v1_hi = V_cap_hi(d1_lo)
        rem_hi = sub_i64(S_rem_hi, A1_lo)
        if rem_hi < 0; rem_hi = Int64(0); end
        d1_hi = sub_i64(ONE, shl_i64(A1_lo, 1))
        if d1_hi > ONE; d1_hi = ONE; end
        a1_min = acos_pt(d1_hi)[1]
        a2_hi = IV_LIM2C[2] - a1_min
        if a2_hi < 0; a2_hi = Int64(0); end
        if a2_hi > IV_HALF_PI[2]; a2_hi = IV_HALF_PI[2]; end
        c_lo = iv_cos_0_pi((a2_hi, a2_hi))[1]
        A2_max = ((ONE - c_lo) + Int64(1)) >> 1
        if A1_hi < A2_max; A2_max = A1_hi; end
        if A_max_hi < A2_max; A2_max = A_max_hi; end
        c_rem = c_caps < 0 ? -1 : (c_caps - 1)
        tot = check_i64(Int128(v1_hi) + Int128(caps_upper_greedy(c_rem, rem_hi, A2_max)))
        if tot > best
            best = tot
        end
    end
    return g < best ? g : best
end

function certify_theorem_B(tb_cfg)::Tuple{Rational{BigInt},Int64}
    d_inf1_r = parse_rat(get_req(tb_cfg, "d_inf1", "theorem_b"), "theorem_b.d_inf1")
    nb = parse_bounded_int(get_req(tb_cfg, "nb_caps", "theorem_b"), 32, 4096, "theorem_b.nb_caps")
    S_rem_hi = ONE - IV_ALPHA[1]
    cap_hi = caps_upper_tight(-1, S_rem_hi, HALF, nb)
    delta_lo = check_i64(Int128(ONE) - (Int128(IV_ALPHA[2]) + Int128(cap_hi)))
    require(BigInt(delta_lo) // BigInt(ONE) >= d_inf1_r, "Theorem B delta_infty(inf, 1) failed")
    return (d_inf1_r, delta_lo)
end

const FIXED_RHOS_RAW = Int64[
    iv_from_rat(BigInt(n) // BigInt(100))[1] for n in (78, 58, 42, 28, 17, 9, 4)
]

function certify_theorem_C1(tc1_cfg, d_inf1_r::Rational{BigInt})::Tuple{Rational{BigInt},Int}
    d_inf2_r = parse_rat(get_req(tc1_cfg, "d_inf2", "theorem_c1"), "theorem_c1.d_inf2")
    r_cut_r = parse_rat(get_req(tc1_cfg, "r_cut", "theorem_c1"), "theorem_c1.r_cut")
    require(BigInt(0) // BigInt(1) < d_inf2_r && d_inf2_r < d_inf1_r, "C1 d_inf2 out of range")
    require(BigInt(0) // BigInt(1) < r_cut_r && r_cut_r <= BigInt(1) // BigInt(1), "C1 r_cut out of range")
    require((r_cut_r * r_cut_r * r_cut_r) * d_inf1_r >= d_inf2_r, "C1 induction r_cut^3 * d_inf1 < d_inf2")

    target_V = ONE - iv_from_rat(d_inf2_r)[2]
    r_cut_hi = iv_from_rat(r_cut_r)[2]
    stk = Tuple{Int64,Int64,Int64,Int64,Int}[(Int64(0), ONE, -ONE, r_cut_hi, 0)]
    nodes = 0
    eps_rho = ONE >> 14
    rhos_try = Vector{Int64}(undef, 9)
    while !isempty(stk)
        dlo, dhi, slo, shi, dep = pop!(stk)
        nodes += 1
        require(nodes <= 100000, "C1 node cap exceeded")
        A1_lo = A_wedge_box_lo(dhi, slo, ONE)
        S_rem_hi = ONE - IV_ALPHA[1] - A1_lo
        if S_rem_hi < 0
            continue
        end
        sumV_hi = check_i64(Int128(IV_ALPHA[2]) + Int128(V_wedge_box_hi(dlo, shi)))
        if Int128(sumV_hi) + Int128(caps_upper_greedy(-1, S_rem_hi, HALF)) <= Int128(target_V)
            continue
        end
        A_max = HALF < S_rem_hi ? HALF : S_rem_hi
        pruned = false
        nr = 7
        for i in 1:7
            rhos_try[i] = FIXED_RHOS_RAW[i]
        end
        if eps_rho < slo && slo < ONE
            nr += 1; rhos_try[nr] = slo
        end
        if eps_rho < dhi && dhi < ONE
            nr += 1; rhos_try[nr] = dhi
        end
        for idx_r in 1:nr
            rho = rhos_try[idx_r]
            rem_hi = ONE - IV_ALPHA[1] - A_wedge_box_lo(dhi, slo, rho)
            if rem_hi < 0
                pruned = true
                break
            end
            if rem_hi < HALF
                tmp = sub_i64(ONE, shl_i64(rem_hi, 1))
                dc_min = mul_dn(rho, tmp > 0 ? tmp : Int64(0))
                ac_hi = ((ONE - dc_min) + Int64(1)) >> 1
                if ac_hi < A_max; A_max = ac_hi; end
            end
        end
        if pruned
            continue
        end
        if slo > eps_rho && dhi < slo
            am = acos_pt(div_up(dhi, slo))[1]
            ac_lim = IV_LIM2C[2] - am
            if ac_lim < 0; ac_lim = Int64(0); end
            if ac_lim > IV_HALF_PI[2]; ac_lim = IV_HALF_PI[2]; end
            dc_min = mul_dn(slo, iv_cos_0_pi((ac_lim, ac_lim))[1])
            ac_hi = ((ONE - dc_min) + Int64(1)) >> 1
            if ac_hi < A_max; A_max = ac_hi; end
        end
        if Int128(sumV_hi) + Int128(caps_upper_greedy(-1, S_rem_hi, A_max)) <= Int128(target_V)
            continue
        end
        if Int128(sumV_hi) + Int128(caps_upper_tight(-1, S_rem_hi, A_max, 32)) <= Int128(target_V)
            continue
        end
        require(dep < 24, "C1 depth cap exceeded")
        if (dhi - dlo) >= (shi - slo)
            mid = (dlo + dhi) >> 1
            push!(stk, (dlo, mid, slo, shi, dep + 1))
            push!(stk, (mid, dhi, slo, shi, dep + 1))
        else
            mid = (slo + shi) >> 1
            push!(stk, (dlo, dhi, slo, mid, dep + 1))
            push!(stk, (dlo, dhi, mid, shi, dep + 1))
        end
    end
    return (d_inf2_r, nodes)
end

# ---------------------------------------------------------------------------
# Pure-2D Shared-Vertex Psi Profile + Clarke-MVF Pure-2D Multi-Radius Dual LP
# ---------------------------------------------------------------------------
function precompute_av_grid(r_cuts_hi::Vector{Int64}, ND::Int, NS::Int)
    d_pts = Vector{Int64}(undef, ND + 1)
    for i in 0:ND
        d_pts[i + 1] = i == 0 ? Int64(0) : (i == ND ? ONE : lin_lo(Int64(0), ONE, i, ND))
    end
    r_top = maximum(r_cuts_hi)
    s_span = r_top + ONE
    s_set = Set{Int64}((-ONE, r_top))
    for r_c in r_cuts_hi
        push!(s_set, r_c)
    end
    for j in 1:(NS - 1)
        push!(s_set, lin_lo(-ONE, s_span, j, NS))
    end
    s_pts = sort(collect(s_set))
    ns_tot = length(s_pts) - 1
    A_grid = Matrix{Int64}(undef, ND + 1, ns_tot + 1)
    V_grid = Matrix{Int64}(undef, ND + 1, ns_tot + 1)
    for i in 1:(ND + 1)
        dv = d_pts[i]
        for j in 1:(ns_tot + 1)
            a_iv, v_iv = iv_AV_wedge_point(dv, -s_pts[j])
            A_grid[i, j] = a_iv[1]
            V_grid[i, j] = v_iv[2]
        end
    end
    return (d_pts, s_pts, A_grid, V_grid)
end

function build_psi_from_grid(d_pts::Vector{Int64}, s_pts::Vector{Int64}, A_grid::Matrix{Int64}, V_grid::Matrix{Int64},
                             r_max_hi::Int64, dc_hi_raw::Int64, hA_raw::Int64, B::Int)::Vector{Int64}
    psi = zeros(Int64, B + 1)
    nd = length(d_pts) - 1
    ns = length(s_pts) - 1
    eps_s = ONE >> 28
    for j in 1:ns
        slo = s_pts[j]
        if slo >= r_max_hi
            break
        end
        d1_min_lo = Int64(0)
        if dc_hi_raw >= 0 && slo > dc_hi_raw && slo > eps_s
            ac_min = acos_pt(div_up(dc_hi_raw, slo))[1]
            aw_hi = IV_LIM2C[2] - ac_min
            if aw_hi < 0; aw_hi = Int64(0); end
            if aw_hi > IV_HALF_PI[2]; aw_hi = IV_HALF_PI[2]; end
            d1_min_lo = mul_dn(slo, iv_cos_0_pi((aw_hi, aw_hi))[1])
        end
        for i in 1:nd
            if d_pts[i + 1] < d1_min_lo
                continue
            end
            A_lo = A_grid[i + 1, j]
            V_hi = V_grid[i, j + 1]
            k = Int(fld(A_lo, hA_raw))
            if k < 0; k = 0; end
            if k <= B && V_hi > psi[k + 1]
                psi[k + 1] = V_hi
            end
        end
    end
    for k in 2:(B + 1)
        if psi[k - 1] > psi[k]
            psi[k] = psi[k - 1]
        end
    end
    return psi
end

function max_conv_psi(a::Vector{Int64}, b::Vector{Int64})::Vector{Int64}
    n = length(a)
    out = zeros(Int64, n)
    for k in 1:n
        mx = Int64(0)
        for i in 1:k
            s = check_i64(Int128(a[i]) + Int128(b[k - i + 1]))
            if s > mx
                mx = s
            end
        end
        out[k] = mx
    end
    return out
end

@inline function iv_clamp_unit(x::Tuple{Int64,Int64})::Tuple{Int64,Int64}
    lo = x[1] < -ONE ? -ONE : (x[1] > ONE ? ONE : x[1])
    hi = x[2] < -ONE ? -ONE : (x[2] > ONE ? ONE : x[2])
    return (lo, hi)
end

@inline function clamp_div_dn_unit(num::Int64, den::Int64)::Int64
    if num >= den; return ONE; end
    if num <= -den; return -ONE; end
    return div_dn(num, den)
end

@inline function clamp_div_up_unit(num::Int64, den::Int64)::Int64
    if num >= den; return ONE; end
    if num <= -den; return -ONE; end
    return div_up(num, den)
end

function iv_grad_AV_box(u1::Tuple{Int64,Int64}, u2::Tuple{Int64,Int64}, need_V::Bool)
    if u1[1] >= ONE || u2[1] >= ONE || (u1[2] <= -ONE && u2[2] <= -ONE)
        z = (Int64(0), Int64(0))
        return (z, z, z, z)
    end
    hasA = false; dA1_lo = Int64(0); dA1_hi = Int64(0); dA2_lo = Int64(0); dA2_hi = Int64(0)
    hasV = false; dV1_lo = Int64(0); dV1_hi = Int64(0); dV2_lo = Int64(0); dV2_hi = Int64(0)

    @inline function addA!(a1::Tuple{Int64,Int64}, a2::Tuple{Int64,Int64})
        if !hasA
            hasA = true; dA1_lo = a1[1]; dA1_hi = a1[2]; dA2_lo = a2[1]; dA2_hi = a2[2]
        else
            if a1[1] < dA1_lo; dA1_lo = a1[1]; end
            if a1[2] > dA1_hi; dA1_hi = a1[2]; end
            if a2[1] < dA2_lo; dA2_lo = a2[1]; end
            if a2[2] > dA2_hi; dA2_hi = a2[2]; end
        end
    end
    @inline function addV!(v1::Tuple{Int64,Int64}, v2::Tuple{Int64,Int64})
        if !hasV
            hasV = true; dV1_lo = v1[1]; dV1_hi = v1[2]; dV2_lo = v2[1]; dV2_hi = v2[2]
        else
            if v1[1] < dV1_lo; dV1_lo = v1[1]; end
            if v1[2] > dV1_hi; dV1_hi = v1[2]; end
            if v2[1] < dV2_lo; dV2_lo = v2[1]; end
            if v2[2] > dV2_hi; dV2_hi = v2[2]; end
        end
    end

    z = (Int64(0), Int64(0))
    if u1[2] >= ONE || u2[2] >= ONE || (u1[1] <= -ONE && u2[1] <= -ONE)
        addA!(z, z)
        if need_V; addV!(z, z); end
    end

    x1 = iv_clamp_unit(u1); x2 = iv_clamp_unit(u2)
    om1_raw = iv_sub((ONE, ONE), iv_sqr(x1))
    om1 = (om1_raw[1] < 0 ? Int64(0) : om1_raw[1], om1_raw[2] < 0 ? Int64(0) : om1_raw[2])
    om2_raw = iv_sub((ONE, ONE), iv_sqr(x2))
    om2 = (om2_raw[1] < 0 ? Int64(0) : om2_raw[1], om2_raw[2] < 0 ? Int64(0) : om2_raw[2])
    cap1_dv = need_V ? (-mul_up(IV_3Q[2], om1[2]), -mul_dn(IV_3Q[1], om1[1])) : z
    cap2_dv = need_V ? (-mul_up(IV_3Q[2], om2[2]), -mul_dn(IV_3Q[1], om2[1])) : z
    mhalf = (-HALF, -HALF)

    if u1[1] <= -ONE && u2[2] > -ONE
        addA!(z, mhalf)
        if need_V; addV!(z, cap2_dv); end
    end
    if u2[1] <= -ONE && u1[2] > -ONE
        addA!(mhalf, z)
        if need_V; addV!(cap1_dv, z); end
    end

    if x1[1] < ONE && x2[1] < ONE && x1[2] > -ONE && x2[2] > -ONE
        a1 = (acos_pt(x1[2])[1], acos_pt(x1[1])[2])
        a2 = (acos_pt(x2[2])[1], acos_pt(x2[1])[2])
        if a1[1] + a2[1] <= IV_PSI[2]
            addA!(z, z)
            if need_V; addV!(z, z); end
        end
        if a1[2] - a2[1] >= IV_PSI[1]
            addA!(z, mhalf)
            if need_V; addV!(z, cap2_dv); end
        end
        if a2[2] - a1[1] >= IV_PSI[1]
            addA!(mhalf, z)
            if need_V; addV!(cap1_dv, z); end
        end
        if a1[2] + a2[2] >= IV_2PI_M_PSI[1]
            addA!(mhalf, mhalf)
            if need_V; addV!(cap1_dv, cap2_dv); end
        end
        if (a1[2] + a2[2] > IV_PSI[1] && a1[1] - a2[2] < IV_PSI[2] &&
            a2[1] - a1[2] < IV_PSI[2] && a1[1] + a2[1] < IV_2PI_M_PSI[2])
            xe1 = iv_div(iv_add(x2, iv_mul(x1, IV_COS)), IV_SIN)
            xe2 = iv_div(iv_add(x1, iv_mul(x2, IV_COS)), IV_SIN)
            R1 = iv_sqrt(om1); R2 = iv_sqrt(om2)
            eps_r = ONE >> 38
            if R1[1] > eps_r
                q1 = iv_clamp_unit(iv_div(xe1, R1))
                ang1 = (acos_pt(q1[2])[1], acos_pt(q1[1])[2])
            else
                ang1 = (Int64(0), IV_PI[2])
            end
            if R2[1] > eps_r
                q2 = iv_clamp_unit(iv_div(xe2, R2))
                ang2 = (acos_pt(q2[2])[1], acos_pt(q2[1])[2])
            else
                ang2 = (Int64(0), IV_PI[2])
            end
            gA1 = iv_div((-ang1[2], -ang1[1]), IV_2PI)
            gA2 = iv_div((-ang2[2], -ang2[1]), IV_2PI)
            addA!((gA1[1] < -HALF ? -HALF : gA1[1], gA1[2] > 0 ? Int64(0) : gA1[2]),
                  (gA2[1] < -HALF ? -HALF : gA2[1], gA2[2] > 0 ? Int64(0) : gA2[2]))
            if need_V
                ze2 = iv_sub(om1, iv_sqr(xe1))
                ze = iv_sqrt((ze2[1] < 0 ? Int64(0) : ze2[1], ze2[2] < 0 ? Int64(0) : ze2[2]))
                F1 = iv_sub(iv_mul(om1, ang1), iv_mul(xe1, ze))
                F2 = iv_sub(iv_mul(om2, ang2), iv_mul(xe2, ze))
                F1_cap = mul_up(IV_PI[2], om1[2])
                F2_cap = mul_up(IV_PI[2], om2[2])
                F1 = (F1[1] < 0 ? Int64(0) : F1[1], F1[2] > F1_cap ? F1_cap : (F1[2] < 0 ? Int64(0) : F1[2]))
                F2 = (F2[1] < 0 ? Int64(0) : F2[1], F2[2] > F2_cap ? F2_cap : (F2[2] < 0 ? Int64(0) : F2[2]))
                addV!(iv_div((mulc_i64(Int64(-3), F1[2]), mulc_i64(Int64(-3), F1[1])), IV_4PI),
                      iv_div((mulc_i64(Int64(-3), F2[2]), mulc_i64(Int64(-3), F2[1])), IV_4PI))
            end
        end
    end
    return ((dA1_lo, dA1_hi), (dA2_lo, dA2_hi), (dV1_lo, dV1_hi), (dV2_lo, dV2_hi))
end

function certify_2d_dual_Mw(r_max_hi::Int64, rhos_iv::Vector{Tuple{Int64,Int64}},
                            lams_lo::Vector{Int64}, lams_hi::Vector{Int64},
                            target_Mw_raw::Int64, dc_hi_raw::Int64)::Int
    M = length(rhos_iv)
    stk = Tuple{Int64,Int64,Int64,Int64,Int}[(Int64(0), ONE, -ONE, r_max_hi, 0)]
    nodes = 0
    eps_s = ONE >> 28
    while !isempty(stk)
        dlo, dhi, slo, shi, dep = pop!(stk)
        nodes += 1
        require(nodes <= 250000, "2D dual LP node cap exceeded")
        if dc_hi_raw >= 0 && slo > dc_hi_raw && slo > eps_s
            ac_min = acos_pt(div_up(dc_hi_raw, slo))[1]
            aw_hi = IV_LIM2C[2] - ac_min
            if aw_hi < 0; aw_hi = Int64(0); end
            if aw_hi > IV_HALF_PI[2]; aw_hi = IV_HALF_PI[2]; end
            d1_min_lo = mul_dn(slo, iv_cos_0_pi((aw_hi, aw_hi))[1])
            if dhi < d1_min_lo
                continue
            end
        end
        V_hi = V_wedge_box_hi(dlo, shi)
        sum_lo = Int128(0)
        for k in 1:M
            r_lo, r_hi = rhos_iv[k]
            u1_hi = clamp_div_up_unit(dhi, r_lo)
            u2_hi = (-slo) >= 0 ? clamp_div_up_unit(-slo, r_lo) : clamp_div_up_unit(-slo, r_hi)
            a_lo = iv_AV_wedge_point(u1_hi, u2_hi)[1][1]
            sum_lo += Int128(mul_dn(lams_lo[k], a_lo))
        end
        if Int128(V_hi) - sum_lo <= Int128(target_Mw_raw)
            continue
        end
        if dep >= 4
            dc = (dlo + dhi) >> 1
            sc = (slo + shi) >> 1
            hd = dhi - dc
            hs = shi - sc
            Fc_V = V_wedge_box_hi(dc, sc)
            Fc_A = Int128(0)
            _, _, gVd, gV2 = iv_grad_AV_box((dlo, dhi), (-shi, -slo), true)
            gd_lo = Int128(gVd[1]); gd_hi = Int128(gVd[2])
            gs_lo = -Int128(gV2[2]); gs_hi = -Int128(gV2[1])
            for k in 1:M
                r_lo, r_hi = rhos_iv[k]
                u1c = clamp_div_up_unit(dc, r_lo)
                u2c = (-sc) >= 0 ? clamp_div_up_unit(-sc, r_lo) : clamp_div_up_unit(-sc, r_hi)
                Fc_A += Int128(mul_dn(lams_lo[k], iv_AV_wedge_point(u1c, u2c)[1][1]))
                u1b = (clamp_div_dn_unit(dlo, r_hi), clamp_div_up_unit(dhi, r_lo))
                u2_lo = (-shi) < 0 ? clamp_div_dn_unit(-shi, r_lo) : clamp_div_dn_unit(-shi, r_hi)
                u2_hi = (-slo) >= 0 ? clamp_div_up_unit(-slo, r_lo) : clamp_div_up_unit(-slo, r_hi)
                gA1, gA2, _, _ = iv_grad_AV_box(u1b, (u2_lo, u2_hi), false)
                gd_lo += Int128(mul_div_dn(lams_lo[k], -gA1[2], r_hi))
                gd_hi += Int128(mul_div_up(lams_hi[k], -gA1[1], r_lo))
                gs_lo -= Int128(mul_div_up(lams_hi[k], -gA2[1], r_lo))
                gs_hi -= Int128(mul_div_dn(lams_lo[k], -gA2[2], r_hi))
            end
            mgd128 = (-gd_lo) > gd_hi ? (-gd_lo) : gd_hi
            if mgd128 < 0; mgd128 = -mgd128; end
            mgs128 = (-gs_lo) > gs_hi ? (-gs_lo) : gs_hi
            if mgs128 < 0; mgs128 = -mgs128; end
            mgd = check_i64(mgd128)
            mgs = check_i64(mgs128)
            if (Int128(Fc_V) - Fc_A) + Int128(mul_up(mgd, hd)) + Int128(mul_up(mgs, hs)) <= Int128(target_Mw_raw)
                continue
            end
        end
        require(dep < 32, "2D dual LP certification failed")
        if (dhi - dlo) >= (shi - slo)
            mid = (dlo + dhi) >> 1
            push!(stk, (dlo, mid, slo, shi, dep + 1))
            push!(stk, (mid, dhi, slo, shi, dep + 1))
        else
            mid = (slo + shi) >> 1
            push!(stk, (dlo, dhi, slo, mid, dep + 1))
            push!(stk, (dlo, dhi, mid, shi, dep + 1))
        end
    end
    return nodes
end

function certify_1d_cap_Mc(dc_lo::Int64, dc_hi::Int64, rhos_iv::Vector{Tuple{Int64,Int64}},
                           lams_lo::Vector{Int64}, N::Int = 256)::Int64
    M = length(rhos_iv)
    mx = -LIM
    span = dc_hi - dc_lo
    for i in 0:(N - 1)
        a = i == 0 ? dc_lo : lin_lo(dc_lo, span, i, N)
        b = (i + 1 == N) ? dc_hi : min(dc_hi, lin_hi(dc_lo, span, i + 1, N))
        vc_hi = V_cap_hi(a)
        sum_lo = Int128(0)
        for k in 1:M
            u_hi = div_up(b, rhos_iv[k][1])
            ac_lo = u_hi >= ONE ? Int64(0) : iv_Acap_pt(u_hi)[1]
            sum_lo += Int128(mul_dn(lams_lo[k], ac_lo))
        end
        val = check_i64(Int128(vc_hi) - sum_lo)
        if val > mx
            mx = val
        end
    end
    return mx
end

function certify_2d_caps_Mc(d1_lo::Int64, d1_hi::Int64, rhos_iv::Vector{Tuple{Int64,Int64}},
                            lams_lo::Vector{Int64}, N1::Int = 48, N2::Int = 128)::Int64
    M = length(rhos_iv)
    mx = -LIM
    span1 = d1_hi - d1_lo
    for i in 0:(N1 - 1)
        a1 = i == 0 ? d1_lo : lin_lo(d1_lo, span1, i, N1)
        b1 = (i + 1 == N1) ? d1_hi : min(d1_hi, lin_hi(d1_lo, span1, i + 1, N1))
        ang1_min = acos_pt(b1)[1]
        ang2_max = IV_LIM2C[2] - ang1_min
        if ang2_max < 0
            continue
        end
        d2_lb = ang2_max >= IV_HALF_PI[1] ? Int64(0) : iv_cos_0_pi((ang2_max, ang2_max))[1]
        if a1 > d2_lb; d2_lb = a1; end
        if d2_lb > ONE; continue; end
        f1_hi = V_cap_hi(a1)
        s1_lo = Int128(0)
        for k in 1:M
            u_hi = div_up(b1, rhos_iv[k][1])
            ac_lo = u_hi >= ONE ? Int64(0) : iv_Acap_pt(u_hi)[1]
            s1_lo += Int128(mul_dn(lams_lo[k], ac_lo))
        end
        val1 = check_i64(Int128(f1_hi) - s1_lo)
        f2_max = certify_1d_cap_Mc(d2_lb, ONE, rhos_iv, lams_lo, N2)
        tot = check_i64(Int128(val1) + Int128(f2_max))
        if tot > mx
            mx = tot
        end
    end
    return mx
end

function parse_dual_weights(bin_obj, expected_w::Int, ctx::String)
    raw_rhos = get_req(bin_obj, "rhos", ctx)
    raw_lams = get_req(bin_obj, "lams", ctx)
    raw_mws = get_req(bin_obj, "mw_targets", ctx)
    require((raw_rhos isa Vector) && (raw_lams isa Vector) && length(raw_rhos) == length(raw_lams) && 1 <= length(raw_rhos) <= 64,
            ctx * ": rhos/lams")
    require((raw_mws isa Vector) && length(raw_mws) == expected_w, ctx * ": mw_targets len")
    M = length(raw_rhos)
    rhos_iv = Vector{Tuple{Int64,Int64}}(undef, M)
    lams_lo = Vector{Int64}(undef, M)
    lams_hi = Vector{Int64}(undef, M)
    sum_lam_hi = Int64(0)
    for k in 1:M
        rr = parse_rat(raw_rhos[k], ctx * ".rho")
        lr = parse_rat(raw_lams[k], ctx * ".lam")
        require(BigInt(1) // BigInt(1000) <= rr && rr <= BigInt(1) // BigInt(1), ctx * ".rho out of [1/1000,1]")
        require(BigInt(0) // BigInt(1) <= lr && lr <= BigInt(100) // BigInt(1), ctx * ".lam out of [0,100]")
        rhos_iv[k] = iv_from_rat(rr)
        li = iv_from_rat(lr)
        lams_lo[k] = li[1]
        lams_hi[k] = li[2]
        sum_lam_hi = check_i64(Int128(sum_lam_hi) + Int128(li[2]))
    end
    mw_targets = Vector{Int64}(undef, expected_w)
    for i in 1:expected_w
        mr = parse_rat(raw_mws[i], ctx * ".mw")
        require(BigInt(-10) // BigInt(1) <= mr && mr <= BigInt(10) // BigInt(1), ctx * ".mw out of [-10,10]")
        mw_targets[i] = iv_from_rat(mr)[2]
    end
    return (rhos_iv, lams_lo, lams_hi, sum_lam_hi, mw_targets)
end

function certify_theorem_C2_23(cfg, d_inf2_r::Rational{BigInt}, d_inf1_r::Rational{BigInt})::Tuple{Rational{BigInt},Int}
    d_23_r = parse_rat(get_req(cfg, "d_23", "c2_23"), "c2_23.d_23")
    r_raw = get_req(cfg, "r_vec", "c2_23")
    require((r_raw isa Vector) && length(r_raw) == 2, "c2_23.r_vec len 2")
    r1_r = parse_rat(r_raw[1], "c2_23.r[0]")
    r2_r = parse_rat(r_raw[2], "c2_23.r[1]")
    require(BigInt(0) // BigInt(1) < r2_r && r2_r <= r1_r && r1_r <= BigInt(1) // BigInt(1), "c2_23 r ordering")
    require((r1_r^3) * d_inf2_r >= d_23_r, "c2_23 r1^3 * d_inf2 < d_23")
    require((r2_r^3) * d_inf1_r >= d_23_r, "c2_23 r2^3 * d_inf1 < d_23")

    dc_sw_r = parse_rat(get_req(cfg, "dc_switch", "c2_23"), "c2_23.dc_switch")
    blocks_raw = get_req(cfg, "psi_blocks", "c2_23")
    require((blocks_raw isa Vector) && length(blocks_raw) >= 2, "c2_23.psi_blocks")
    blocks_r = Rational{BigInt}[parse_rat(s, "c2_23.psi_blocks") for s in blocks_raw]
    require(blocks_r[1] == BigInt(0) // BigInt(1) && blocks_r[end] == dc_sw_r, "c2_23 psi_blocks endpoints")
    for i in 1:(length(blocks_r) - 1)
        require(blocks_r[i] < blocks_r[i + 1], "c2_23 psi_blocks strictly increasing")
    end

    sub_d1 = parse_bounded_int(get_req(cfg, "psi_sub_d1", "c2_23"), 4, 64, "c2_23.psi_sub_d1")
    n_d2 = parse_bounded_int(get_req(cfg, "psi_n_d2", "c2_23"), 10, 200, "c2_23.psi_n_d2")
    nd = parse_bounded_int(get_req(cfg, "psi_nd", "c2_23"), 40, 400, "c2_23.psi_nd")
    ns = parse_bounded_int(get_req(cfg, "psi_ns", "c2_23"), 40, 400, "c2_23.psi_ns")
    hA_r = parse_rat(get_req(cfg, "psi_h_area", "c2_23"), "c2_23.psi_h_area")
    require(BigInt(0) // BigInt(1) < hA_r && hA_r <= BigInt(1) // BigInt(100), "c2_23.psi_h_area")
    hA_raw = iv_from_rat(hA_r)[1]

    r1_hi = iv_from_rat(r1_r)[2]
    r2_hi = iv_from_rat(r2_r)[2]
    d23_hi = iv_from_rat(d_23_r)[2]
    B_max = Int(fld(ONE - IV_ALPHA[1], hA_raw)) + 1

    d_pts, s_pts, A_grid, V_grid = precompute_av_grid(Int64[r1_hi, r2_hi], nd, ns)
    for bi in 1:(length(blocks_r) - 1)
        ba_r = blocks_r[bi]; bb_r = blocks_r[bi + 1]
        bb_hi = iv_from_rat(bb_r)[2]
        p1 = build_psi_from_grid(d_pts, s_pts, A_grid, V_grid, r1_hi, bb_hi, hA_raw, B_max)
        p2 = build_psi_from_grid(d_pts, s_pts, A_grid, V_grid, r2_hi, bb_hi, hA_raw, B_max)
        conv = max_conv_psi(p1, p2)
        for s_i in 0:(sub_d1 - 1)
            d1a = iv_from_rat(ba_r + (bb_r - ba_r) * (BigInt(s_i) // BigInt(sub_d1)))[1]
            d1b = iv_from_rat(ba_r + (bb_r - ba_r) * (BigInt(s_i + 1) // BigInt(sub_d1)))[2]
            ang1_min = acos_pt(d1b)[1]
            ang2_max = IV_LIM2C[2] - ang1_min
            if ang2_max < 0; continue; end
            d2_lb = ang2_max >= IV_HALF_PI[1] ? Int64(0) : iv_cos_0_pi((ang2_max, ang2_max))[1]
            if d1a > d2_lb; d2_lb = d1a; end
            span2 = ONE - d2_lb
            ac1_lo = iv_Acap_pt(d1b)[1]
            vc1_hi = V_cap_hi(d1a)
            for j in 0:(n_d2 - 1)
                d2a = j == 0 ? d2_lb : lin_lo(d2_lb, span2, j, n_d2)
                d2b = (j + 1 == n_d2) ? ONE : min(ONE, lin_hi(d2_lb, span2, j + 1, n_d2))
                s_rem_hi = ONE - IV_ALPHA[1] - ac1_lo - iv_Acap_pt(d2b)[1]
                if s_rem_hi < 0; continue; end
                k_idx = Int(fld(s_rem_hi, hA_raw))
                if k_idx > B_max; k_idx = B_max; end
                tot_hi = check_i64(Int128(IV_ALPHA[2]) + Int128(vc1_hi) + Int128(V_cap_hi(d2a)) + Int128(conv[k_idx + 1]))
                require(Int128(ONE) - Int128(tot_hi) >= Int128(d23_hi), "c2_23 Psi check failed")
            end
        end
    end

    dual_bins = get_req(cfg, "dual_bins", "c2_23")
    require((dual_bins isa Vector) && !isempty(dual_bins), "c2_23.dual_bins nonempty")
    cur_lo = dc_sw_r
    tot_nodes = 0
    for idx_b in 1:length(dual_bins)
        bobj = dual_bins[idx_b]
        dlo_r = parse_rat(get_req(bobj, "dc_lo", "c2_23.bin"), "c2_23.bin.dc_lo")
        dhi_r = parse_rat(get_req(bobj, "dc_hi", "c2_23.bin"), "c2_23.bin.dc_hi")
        require(dlo_r == cur_lo && dlo_r < dhi_r && dhi_r <= BigInt(1) // BigInt(1), "c2_23.bin non-contiguous")
        cur_lo = dhi_r
        rhos_iv, lams_lo, lams_hi, sum_lam_hi, mw_tgts = parse_dual_weights(bobj, 2, "c2_23.bin")
        dlo_raw = iv_from_rat(dlo_r)[1]
        dhi_raw = iv_from_rat(dhi_r)[2]
        mc_hi = certify_2d_caps_Mc(dlo_raw, dhi_raw, rhos_iv, lams_lo)
        tot_nodes += certify_2d_dual_Mw(r1_hi, rhos_iv, lams_lo, lams_hi, mw_tgts[1], dhi_raw)
        tot_nodes += certify_2d_dual_Mw(r2_hi, rhos_iv, lams_lo, lams_hi, mw_tgts[2], dhi_raw)
        obj_hi = check_i64(Int128(mul_up(sum_lam_hi, ONE - IV_ALPHA[1])) + Int128(mc_hi) + Int128(mw_tgts[1]) + Int128(mw_tgts[2]))
        delta_lo = check_i64(Int128(ONE) - Int128(IV_ALPHA[2]) - Int128(obj_hi))
        require(delta_lo >= d23_hi, "c2_23 Dual bin below d_23")
    end
    require(cur_lo == BigInt(1) // BigInt(1), "c2_23 dual_bins do not reach 1")
    return (d_23_r, tot_nodes)
end

function certify_theorem_C3_14(cfg, d_23_r::Rational{BigInt}, d_inf2_r::Rational{BigInt}, d_inf1_r::Rational{BigInt})::Tuple{Rational{BigInt},Int}
    d_14_r = parse_rat(get_req(cfg, "d_14", "c3_14"), "c3_14.d_14")
    r_raw = get_req(cfg, "r_vec", "c3_14")
    require((r_raw isa Vector) && length(r_raw) == 3, "c3_14.r_vec len 3")
    r_r = Rational{BigInt}[parse_rat(r_raw[i], "c3_14.r") for i in 1:3]
    require(BigInt(0) // BigInt(1) < r_r[3] && r_r[3] <= r_r[2] && r_r[2] <= r_r[1] && r_r[1] <= BigInt(1) // BigInt(1), "c3_14 r ordering")
    require((r_r[1]^3) * d_23_r >= d_14_r, "c3_14 r0^3 * d_23 < d_14")
    require((r_r[2]^3) * d_inf2_r >= d_14_r, "c3_14 r1^3 * d_inf2 < d_14")
    require((r_r[3]^3) * d_inf1_r >= d_14_r, "c3_14 r2^3 * d_inf1 < d_14")

    dc_sw_r = parse_rat(get_req(cfg, "dc_switch", "c3_14"), "c3_14.dc_switch")
    blocks_raw = get_req(cfg, "psi_blocks", "c3_14")
    require((blocks_raw isa Vector) && length(blocks_raw) >= 2, "c3_14.psi_blocks")
    blocks_r = Rational{BigInt}[parse_rat(s, "c3_14.psi_blocks") for s in blocks_raw]
    require(blocks_r[1] == BigInt(0) // BigInt(1) && blocks_r[end] == dc_sw_r, "c3_14 psi_blocks endpoints")
    for i in 1:(length(blocks_r) - 1)
        require(blocks_r[i] < blocks_r[i + 1], "c3_14 psi_blocks strictly increasing")
    end

    sub_d1 = parse_bounded_int(get_req(cfg, "psi_sub_d1", "c3_14"), 4, 64, "c3_14.psi_sub_d1")
    nd = parse_bounded_int(get_req(cfg, "psi_nd", "c3_14"), 40, 400, "c3_14.psi_nd")
    ns = parse_bounded_int(get_req(cfg, "psi_ns", "c3_14"), 40, 400, "c3_14.psi_ns")
    hA_r = parse_rat(get_req(cfg, "psi_h_area", "c3_14"), "c3_14.psi_h_area")
    require(BigInt(0) // BigInt(1) < hA_r && hA_r <= BigInt(1) // BigInt(100), "c3_14.psi_h_area")
    hA_raw = iv_from_rat(hA_r)[1]

    r_hi = Int64[iv_from_rat(x)[2] for x in r_r]
    d14_hi = iv_from_rat(d_14_r)[2]
    B_max = Int(fld(ONE - IV_ALPHA[1], hA_raw)) + 1

    d_pts, s_pts, A_grid, V_grid = precompute_av_grid(r_hi, nd, ns)
    for bi in 1:(length(blocks_r) - 1)
        ba_r = blocks_r[bi]; bb_r = blocks_r[bi + 1]
        bb_hi = iv_from_rat(bb_r)[2]
        p1 = build_psi_from_grid(d_pts, s_pts, A_grid, V_grid, r_hi[1], bb_hi, hA_raw, B_max)
        p2 = build_psi_from_grid(d_pts, s_pts, A_grid, V_grid, r_hi[2], bb_hi, hA_raw, B_max)
        p3 = build_psi_from_grid(d_pts, s_pts, A_grid, V_grid, r_hi[3], bb_hi, hA_raw, B_max)
        conv = max_conv_psi(max_conv_psi(p1, p2), p3)
        for s_i in 0:(sub_d1 - 1)
            d1a = iv_from_rat(ba_r + (bb_r - ba_r) * (BigInt(s_i) // BigInt(sub_d1)))[1]
            d1b = iv_from_rat(ba_r + (bb_r - ba_r) * (BigInt(s_i + 1) // BigInt(sub_d1)))[2]
            s_rem_hi = ONE - IV_ALPHA[1] - iv_Acap_pt(d1b)[1]
            if s_rem_hi < 0; continue; end
            k_idx = Int(fld(s_rem_hi, hA_raw))
            if k_idx > B_max; k_idx = B_max; end
            tot_hi = check_i64(Int128(IV_ALPHA[2]) + Int128(V_cap_hi(d1a)) + Int128(conv[k_idx + 1]))
            require(Int128(ONE) - Int128(tot_hi) >= Int128(d14_hi), "c3_14 Psi check failed")
        end
    end

    dual_bins = get_req(cfg, "dual_bins", "c3_14")
    require((dual_bins isa Vector) && !isempty(dual_bins), "c3_14.dual_bins nonempty")
    cur_lo = dc_sw_r
    tot_nodes = 0
    for idx_b in 1:length(dual_bins)
        bobj = dual_bins[idx_b]
        dlo_r = parse_rat(get_req(bobj, "dc_lo", "c3_14.bin"), "c3_14.bin.dc_lo")
        dhi_r = parse_rat(get_req(bobj, "dc_hi", "c3_14.bin"), "c3_14.bin.dc_hi")
        require(dlo_r == cur_lo && dlo_r < dhi_r && dhi_r <= BigInt(1) // BigInt(1), "c3_14.bin non-contiguous")
        cur_lo = dhi_r
        rhos_iv, lams_lo, lams_hi, sum_lam_hi, mw_tgts = parse_dual_weights(bobj, 3, "c3_14.bin")
        dlo_raw = iv_from_rat(dlo_r)[1]
        dhi_raw = iv_from_rat(dhi_r)[2]
        mc_hi = certify_1d_cap_Mc(dlo_raw, dhi_raw, rhos_iv, lams_lo)
        for i in 1:3
            tot_nodes += certify_2d_dual_Mw(r_hi[i], rhos_iv, lams_lo, lams_hi, mw_tgts[i], dhi_raw)
        end
        obj_hi = check_i64(Int128(mul_up(sum_lam_hi, ONE - IV_ALPHA[1])) + Int128(mc_hi) + Int128(mw_tgts[1]) + Int128(mw_tgts[2]) + Int128(mw_tgts[3]))
        delta_lo = check_i64(Int128(ONE) - Int128(IV_ALPHA[2]) - Int128(obj_hi))
        require(delta_lo >= d14_hi, "c3_14 Dual bin below d_14")
    end
    require(cur_lo == BigInt(1) // BigInt(1), "c3_14 dual_bins do not reach 1")
    return (d_14_r, tot_nodes)
end

function certify_theorem_C4_05(cfg, d_14_r::Rational{BigInt}, d_23_r::Rational{BigInt},
                               d_inf2_r::Rational{BigInt}, d_inf1_r::Rational{BigInt})::Tuple{Rational{BigInt},Int64,Int}
    d_05_r = parse_rat(get_req(cfg, "d_05", "c4_05"), "c4_05.d_05")
    r_raw = get_req(cfg, "r_vec", "c4_05")
    require((r_raw isa Vector) && length(r_raw) == 4, "c4_05.r_vec len 4")
    r_r = Rational{BigInt}[parse_rat(r_raw[i], "c4_05.r") for i in 1:4]
    require(BigInt(0) // BigInt(1) < r_r[4] && r_r[4] <= r_r[3] && r_r[3] <= r_r[2] && r_r[2] <= r_r[1] && r_r[1] <= BigInt(1) // BigInt(1), "c4_05 r ordering")
    children = (d_14_r, d_23_r, d_inf2_r, d_inf1_r)
    for i in 1:4
        require((r_r[i]^3) * children[i] >= d_05_r, "c4_05 r^3 * child < d_05")
    end
    rhos_iv, lams_lo, lams_hi, sum_lam_hi, mw_tgts = parse_dual_weights(cfg, 4, "c4_05")
    r_hi = Int64[iv_from_rat(x)[2] for x in r_r]
    tot_nodes = 0
    for i in 1:4
        tot_nodes += certify_2d_dual_Mw(r_hi[i], rhos_iv, lams_lo, lams_hi, mw_tgts[i], Int64(-1))
    end
    obj_hi = check_i64(Int128(mul_up(sum_lam_hi, ONE - IV_ALPHA[1])) + Int128(mw_tgts[1]) + Int128(mw_tgts[2]) + Int128(mw_tgts[3]) + Int128(mw_tgts[4]))
    delta_lo = check_i64(Int128(ONE) - Int128(IV_ALPHA[2]) - Int128(obj_hi))
    d05_hi = iv_from_rat(d_05_r)[2]
    require(delta_lo >= d05_hi, "c4_05 Dual bound below d_05")
    return (d_05_r, delta_lo, tot_nodes)
end

function check_corollary_void(cg_lo::Int64, d_05_r::Rational{BigInt}, claimed_void::Rational{BigInt})::Rational{BigInt}
    require(cg_lo > 0 && d_05_r > 0, "Corollary requires C_global > 0 and d_05 > 0")
    b_rat = (BigInt(cg_lo) // BigInt(ONE)) * d_05_r
    cert_void = numerator(b_rat) // (numerator(b_rat) + denominator(b_rat))
    require(cert_void >= claimed_void, "certified b/(1+b) < claimed_void_lb")
    return cert_void
end

function format_decimal_trunc(r::Rational{BigInt}, digits::Int)::String
    neg = r < 0
    ar = neg ? -r : r
    scale = BigInt(10)^digits
    scaled = fld(BigInt(numerator(ar)) * scale, BigInt(denominator(ar)))
    ip, fp = divrem(scaled, scale)
    return (neg ? "-" : "") * string(ip) * "." * lpad(string(fp), digits, '0')
end

function prevalidate_chain_structure(params)
    tb = get_req(params, "theorem_b", "parameters")
    c1 = get_req(params, "theorem_c1", "parameters")
    c2 = get_req(params, "theorem_c2_23", "parameters")
    c3 = get_req(params, "theorem_c3_14", "parameters")
    c4 = get_req(params, "theorem_c4_05", "parameters")

    d_inf1_r = parse_rat(get_req(tb, "d_inf1", "theorem_b"), "theorem_b.d_inf1")
    d_inf2_r = parse_rat(get_req(c1, "d_inf2", "theorem_c1"), "theorem_c1.d_inf2")
    r_cut_r = parse_rat(get_req(c1, "r_cut", "theorem_c1"), "theorem_c1.r_cut")
    require(BigInt(0) // BigInt(1) < d_inf2_r && d_inf2_r < d_inf1_r, "C1 d_inf2 out of range")
    require(BigInt(0) // BigInt(1) < r_cut_r && r_cut_r <= BigInt(1) // BigInt(1), "C1 r_cut out of range")
    require((r_cut_r^3) * d_inf1_r >= d_inf2_r, "C1 induction r_cut^3 * d_inf1 < d_inf2")

    d_23_r = parse_rat(get_req(c2, "d_23", "c2_23"), "c2_23.d_23")
    r23_raw = get_req(c2, "r_vec", "c2_23")
    require((r23_raw isa Vector) && length(r23_raw) == 2, "c2_23 r ordering")
    r23 = Rational{BigInt}[parse_rat(x, "c2_23.r") for x in r23_raw]
    require(BigInt(0) // BigInt(1) < r23[2] && r23[2] <= r23[1] && r23[1] <= BigInt(1) // BigInt(1), "c2_23 r ordering")
    require((r23[1]^3) * d_inf2_r >= d_23_r && (r23[2]^3) * d_inf1_r >= d_23_r, "c2_23 induction")
    dc2 = parse_rat(get_req(c2, "dc_switch", "c2_23"), "c2_23.dc_switch")
    cur = dc2
    db2 = get_req(c2, "dual_bins", "c2_23")
    require((db2 isa Vector) && !isempty(db2), "c2_23.dual_bins")
    for bobj in db2
        lo = parse_rat(get_req(bobj, "dc_lo", "c2_23"), "dc_lo")
        hi = parse_rat(get_req(bobj, "dc_hi", "c2_23"), "dc_hi")
        require(lo == cur && lo < hi && hi <= BigInt(1) // BigInt(1), "c2_23.bin non-contiguous")
        parse_dual_weights(bobj, 2, "c2_23.bin")
        cur = hi
    end
    require(cur == BigInt(1) // BigInt(1), "c2_23 dual_bins do not reach 1")

    d_14_r = parse_rat(get_req(c3, "d_14", "c3_14"), "c3_14.d_14")
    r14_raw = get_req(c3, "r_vec", "c3_14")
    require((r14_raw isa Vector) && length(r14_raw) == 3, "c3_14 r ordering")
    r14 = Rational{BigInt}[parse_rat(x, "c3_14.r") for x in r14_raw]
    require(BigInt(0) // BigInt(1) < r14[3] && r14[3] <= r14[2] && r14[2] <= r14[1] && r14[1] <= BigInt(1) // BigInt(1), "c3_14 r ordering")
    ch14 = (d_23_r, d_inf2_r, d_inf1_r)
    for i in 1:3
        require((r14[i]^3) * ch14[i] >= d_14_r, "c3_14 r^3 * child < d_14")
    end
    dc3 = parse_rat(get_req(c3, "dc_switch", "c3_14"), "c3_14.dc_switch")
    cur = dc3
    db3 = get_req(c3, "dual_bins", "c3_14")
    require((db3 isa Vector) && !isempty(db3), "c3_14.dual_bins")
    for bobj in db3
        lo = parse_rat(get_req(bobj, "dc_lo", "c3_14"), "dc_lo")
        hi = parse_rat(get_req(bobj, "dc_hi", "c3_14"), "dc_hi")
        require(lo == cur && lo < hi && hi <= BigInt(1) // BigInt(1), "c3_14.bin non-contiguous")
        parse_dual_weights(bobj, 3, "c3_14.bin")
        cur = hi
    end
    require(cur == BigInt(1) // BigInt(1), "c3_14 dual_bins do not reach 1")

    d_05_r = parse_rat(get_req(c4, "d_05", "c4_05"), "c4_05.d_05")
    r05_raw = get_req(c4, "r_vec", "c4_05")
    require((r05_raw isa Vector) && length(r05_raw) == 4, "c4_05 r ordering")
    r05 = Rational{BigInt}[parse_rat(x, "c4_05.r") for x in r05_raw]
    require(BigInt(0) // BigInt(1) < r05[4] && r05[4] <= r05[3] && r05[3] <= r05[2] && r05[2] <= r05[1] && r05[1] <= BigInt(1) // BigInt(1), "c4_05 r ordering")
    ch05 = (d_14_r, d_23_r, d_inf2_r, d_inf1_r)
    for i in 1:4
        require((r05[i]^3) * ch05[i] >= d_05_r, "c4_05 r^3 * child < d_05")
    end
    parse_dual_weights(c4, 4, "c4_05")
end

function verify_cert_obj(cert, full_stages::Bool = true)
    require(cert isa Dict, "root must be JSON object")
    require(get_req(cert, "schema_version", "root") == "c102a_ub_cert_v1", "invalid schema_version")
    require(get_req(cert, "world_record_id", "root") == "WR_86", "invalid world_record_id")
    require(get_req(cert, "constant", "root") == "C_102a", "invalid constant")
    require(get_req(cert, "direction", "root") == "UB", "invalid direction")
    require(get_req(cert, "unconditional", "root") === false, "WR #86 C_102a UB must have unconditional == false")

    sota = get_req(cert, "sota_reference", "root")
    sota_sha = sha256_str(canonical_json_str(sota))
    require(sota_sha == PINNED_SOTA_SHA256, "sota_reference SHA-256 mismatch")

    bridge = get_req(cert, "upstream_bridge", "root")
    bridge_sha = sha256_str(canonical_json_str(bridge))
    require(bridge_sha == PINNED_BRIDGE_SHA256, "upstream_bridge SHA-256 mismatch")
    require(get_req(bridge, "upstream_license", "upstream_bridge") == "MIT", "upstream_bridge must be MIT")

    sota_main = parse_rat(get_req(sota, "live_main_sota_ub", "sota"), "sota.main")
    sota_pr1057 = parse_rat(get_req(sota, "live_pr1057_sota_ub", "sota"), "sota.pr1057")

    params = get_req(cert, "parameters", "root")
    sb = parse_bounded_int(get_req(params, "scale_bits", "parameters"), 54, 54, "parameters.scale_bits")
    require(sb == SCALE_BITS, "scale_bits must equal 54")
    claimed_void = parse_rat(get_req(params, "claimed_void_lb", "parameters"), "parameters.claimed_void_lb")
    claimed_ub = parse_rat(get_req(params, "claimed_ub", "parameters"), "parameters.claimed_ub")
    require(claimed_void > 0 && claimed_ub == (BigInt(1) // BigInt(1)) - claimed_void, "claimed_ub != 1 - claimed_void_lb")
    require(claimed_ub < sota_pr1057 && sota_pr1057 < sota_main, "claimed_ub does not strictly beat live main and PR #1057")

    prevalidate_chain_structure(params)
    cg_lo = certify_theorem_A(get_req(params, "theorem_a", "parameters"))
    d_inf1_r, dinf1_lo = certify_theorem_B(get_req(params, "theorem_b", "parameters"))
    if !full_stages
        return Dict{String,Any}("sota_sha" => sota_sha, "bridge_sha" => bridge_sha)
    end

    d_inf2_r, n_c1 = certify_theorem_C1(get_req(params, "theorem_c1", "parameters"), d_inf1_r)
    d_23_r, n_c2 = certify_theorem_C2_23(get_req(params, "theorem_c2_23", "parameters"), d_inf2_r, d_inf1_r)
    d_14_r, n_c3 = certify_theorem_C3_14(get_req(params, "theorem_c3_14", "parameters"), d_23_r, d_inf2_r, d_inf1_r)
    d_05_r, d05_lo, n_c4 = certify_theorem_C4_05(get_req(params, "theorem_c4_05", "parameters"), d_14_r, d_23_r, d_inf2_r, d_inf1_r)

    check_corollary_void(cg_lo, d_05_r, claimed_void)

    return Dict{String,Any}(
        "sota_sha" => sota_sha,
        "bridge_sha" => bridge_sha,
        "cg_lo" => cg_lo,
        "d_inf1_lo" => dinf1_lo,
        "d_inf1" => d_inf1_r,
        "d_inf2" => d_inf2_r,
        "d_23" => d_23_r,
        "d_14" => d_14_r,
        "d_05" => d_05_r,
        "d05_lo" => d05_lo,
        "n_c1" => n_c1,
        "n_c2" => n_c2,
        "n_c3" => n_c3,
        "n_c4" => n_c4,
        "claimed_void" => claimed_void,
        "claimed_ub" => claimed_ub,
        "sota_main" => sota_main,
        "sota_pr1057" => sota_pr1057,
        "gain_main" => sota_main - claimed_ub,
        "gain_pr1057" => sota_pr1057 - claimed_ub,
    )
end

function expect_reject(name::String, fn::Function)
    rejected = false
    try
        fn()
    catch exc
        if exc isa VerificationError
            rejected = true
        else
            rethrow(exc)
        end
    end
    if !rejected
        fail("Negative control " * name * " FAILED TO REJECT")
    end
end

function run_negative_controls(base_cert, res)::Int
    expect_reject("NC-01_float_literal", () -> strict_json_loads_str("{\"x\": 0.999999998}"))
    expect_reject("NC-02_sci_notation", () -> strict_json_loads_str("{\"x\": 1.59e-9}"))
    expect_reject("NC-03_nan_token", () -> strict_json_loads_str("{\"x\": NaN}"))
    expect_reject("NC-04_nested_dup_key", () -> strict_json_loads_str("{\"a\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC-05_invalid_unicode", () -> strict_json_loads_str("{\"s\": \"\\uZZZZ\"}"))
    expect_reject("NC-06_lone_surrogate", () -> strict_json_loads_str("{\"s\": \"\\uD800\"}"))
    expect_reject("NC-07_non_ascii_digit", () -> parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", () -> parse_rat("\u00b2/3", "nc08"))

    c = deepcopy(base_cert); c["unconditional"] = true
    expect_reject("NC-09_forged_unconditional_true", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["sota_reference"]["live_pr1057_sota_ub"] = "1/1"
    expect_reject("NC-10_forged_sota_pin", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["upstream_bridge"]["upstream_license"] = "Apache-2.0"
    expect_reject("NC-11_forged_upstream_bridge", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["parameters"]["claimed_ub"] = "999999999/1000000000"
    expect_reject("NC-12_ub_void_mismatch", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["parameters"]["theorem_a"]["g5"] = "1/2"
    expect_reject("NC-13_theorem_a_g5_violation", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["parameters"]["theorem_b"]["d_inf1"] = "1/5"
    expect_reject("NC-14_theorem_b_inflated_dinf1", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["parameters"]["theorem_c1"]["r_cut"] = "1/10"
    expect_reject("NC-15_c1_induction_radius_violation", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["parameters"]["theorem_c2_23"]["dual_bins"][1]["dc_lo"] = "42/100"
    expect_reject("NC-16_c2_23_bin_gap", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["parameters"]["theorem_c3_14"]["dual_bins"][1]["lams"][1] = "-1/1000"
    expect_reject("NC-17_negative_dual_multiplier", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["parameters"]["theorem_c4_05"]["r_vec"][1] = "1/10"
    expect_reject("NC-18_c4_05_induction_violation", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["parameters"]["theorem_c4_05"]["mw_targets"][1] = "0/1"
    p_nc = c["parameters"]
    expect_reject("NC-19_c4_05_forged_mw_target", () -> certify_theorem_C4_05(
        p_nc["theorem_c4_05"],
        parse_rat(p_nc["theorem_c3_14"]["d_14"], "d14"),
        parse_rat(p_nc["theorem_c2_23"]["d_23"], "d23"),
        parse_rat(p_nc["theorem_c1"]["d_inf2"], "dinf2"),
        parse_rat(p_nc["theorem_b"]["d_inf1"], "dinf1"),
    ))

    c = deepcopy(base_cert); c["parameters"]["theorem_a"]["chord_n_bins"] = BigInt(10)^40
    expect_reject("NC-20_huge_int_bounds", () -> verify_cert_obj(c, false))

    b_rat = (BigInt(res["cg_lo"]) // BigInt(ONE)) * res["d_05"]
    cert_void = numerator(b_rat) // (numerator(b_rat) + denominator(b_rat))
    poc1_void = BigInt(159793703057) // (BigInt(10)^20)
    if !(cert_void < poc1_void && poc1_void < b_rat)
        poc1_void = (b_rat + cert_void) * (BigInt(1) // BigInt(2))
    end
    expect_reject("NC-21_poc1_corollary_b_over_1_plus_b", () -> check_corollary_void(res["cg_lo"], res["d_05"], poc1_void))

    c = deepcopy(base_cert)
    c["parameters"]["claimed_void_lb"] = "8/100000000"
    c["parameters"]["claimed_ub"] = "99999992/100000000"
    c["parameters"]["theorem_c4_05"]["d_05"] = "1/500"
    c["parameters"]["theorem_c4_05"]["r_vec"] = Any["1/1", "1/1", "1/1", "1/1"]
    c["parameters"]["theorem_c4_05"]["mw_targets"] = Any["250/1", "250/1", "250/1", "250/1"]
    expect_reject("NC-22_poc2_mw_targets_wraparound", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert)
    c["parameters"]["theorem_c4_05"]["rhos"] = Any["1/2" for _ in 1:65]
    c["parameters"]["theorem_c4_05"]["lams"] = Any["1/100" for _ in 1:65]
    expect_reject("NC-23_excess_dual_radii_M", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert)
    c["parameters"]["claimed_void_lb"] = "7/10000000"
    c["parameters"]["claimed_ub"] = "9999993/10000000"
    c["parameters"]["theorem_a"]["d"] = "3/10"
    c["parameters"]["theorem_a"]["rv"] = "152409397/1250000000"
    c["parameters"]["theorem_a"]["chord_n_bins"] = 64
    expect_reject("NC-24_poc3_theorem_a_shift_wrap", () -> verify_cert_obj(c, false))

    return 24
end

function rat_fmt(r::Rational{BigInt})::String
    return string(numerator(r)) * "/" * string(denominator(r))
end

function main()::Int
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c102a_ub_cert.json")
    try
        sha256_self_test()
        raw_bytes = read(cert_path)
        cert_sha = sha256_hex(raw_bytes)
        cert = strict_json_loads(raw_bytes)
        res = verify_cert_obj(cert, true)
        nc_passed = run_negative_controls(cert, res)

        println("C_102a UB INDEPENDENT VERIFICATION")
        println("CERT_SHA256: ", cert_sha)
        println("SOTA_PIN_SHA256: ", res["sota_sha"])
        println("BRIDGE_PIN_SHA256: ", res["bridge_sha"])
        println("UNCONDITIONAL: false")
        println("THEOREM_A_C_GLOBAL_LB: ", format_decimal_trunc(BigInt(res["cg_lo"]) // BigInt(ONE), 10))
        println("CHAIN_BOUNDS: inf1=", rat_fmt(res["d_inf1"]), " inf2=", rat_fmt(res["d_inf2"]),
                " c23=", rat_fmt(res["d_23"]), " c14=", rat_fmt(res["d_14"]), " c05=", rat_fmt(res["d_05"]))
        println("CERTIFIED_2D_NODES: c1=", res["n_c1"], " c2=", res["n_c2"], " c3=", res["n_c3"], " c4=", res["n_c4"], " (4D_BNB=0)")
        println("CLAIMED_VOID_LB: ", rat_fmt(res["claimed_void"]))
        println("CLAIMED_UB: ", rat_fmt(res["claimed_ub"]))
        println("CLAIMED_UB_DEC15: ", format_decimal_trunc(res["claimed_ub"], 15))
        println("SOTA_MAIN_UB: ", rat_fmt(res["sota_main"]))
        println("SOTA_PR1057_UB: ", rat_fmt(res["sota_pr1057"]))
        println("GAIN_VS_MAIN: ", rat_fmt(res["gain_main"]))
        println("GAIN_VS_PR1057: ", rat_fmt(res["gain_pr1057"]))
        println("NEGATIVE_CONTROLS: ", nc_passed, "/", nc_passed, " REJECTED")
        println("VERDICT: PASS")
        return 0
    catch exc
        if exc isa VerificationError
            println("REJECTED: ", exc.msg)
            return 1
        elseif exc isa SystemError
            println("REJECTED: file read error")
            return 1
        else
            println("REJECTED: unexpected error: ", typeof(exc))
            return 1
        end
    end
end

exit(main())
