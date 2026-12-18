#!/usr/bin/env julia
# Independent zero-float verifier (Engine 2: pure Base Julia, 0 using/import) for WR #85 (C_18a UB).
# Certifies Marton's conjecture / PFR covering exponent over F_2^n:
#   C_18 <= 99717541/20000000 = 4.98587705  (exact cert 4.985877048047...)
#     < 4985886114361/1000000000000 = 4.985886114361 (live PR #1062, margin -9.064e-6)
#     < 2492945963/500000000 = 4.985891926           (live PR #1100, margin -1.488e-5)
#     < 4986800651/1000000000 = 4.986800651          ([Iqb2026h] live main, margin -9.236e-4).
# UNCONDITIONAL = false (imports MIT-licensed [U2026] Lean 4 MartonPFR semantic bridge and
# native binary-copy Diagram row semantics; upstream_bridge is canonically SHA-256 pinned).
# Zero floats, zero BigFloat, zero @assert, zero using/import.

const MAX_JSON_DEPTH = 128
const MAX_INT_DIGITS = 2000
const MAX_RAT_LEN = 4096
const MAX_BIT_WIDTH = 120

const PINNED_SOTA_SHA256 = "595f3d9e5991b7044d62ed9a88fee081fedf171831aa51c5f5ec466b6132fda2"
const PINNED_BRIDGE_SHA256 = "b8148e70e66af2a27609717b93e71bd144ef0c853989a9d65ff7b7ee55576581"
const ELEMENTARY_START = BigInt(16) // BigInt(1)

const Rat = Rational{BigInt}
const LinVec = Dict{Int,Rat}

struct VerificationError <: Exception
    msg::String
end

fail(msg::String) = throw(VerificationError(msg))
require(cond::Bool, msg::String) = cond ? nothing : fail(msg)

# ---------------------------------------------------------------------------
# Pure-Base Streaming FIPS 180-4 SHA-256 (zero external libs, NIST self-tested)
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
    w::Vector{UInt32}
    buflen::Int
    total_bits::UInt64
end

function Sha256Ctx()
    return Sha256Ctx(
        UInt32[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
               0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19],
        zeros(UInt8, 64), zeros(UInt32, 64), 0, UInt64(0)
    )
end

@inline rotr32(x::UInt32, n::Int) = (x >>> n) | (x << (32 - n))

function sha256_compress!(ctx::Sha256Ctx, block::Vector{UInt8}, offset::Int)
    w = ctx.w
    @inbounds for t in 1:16
        idx = offset + 4 * (t - 1)
        w[t] = (UInt32(block[idx + 1]) << 24) | (UInt32(block[idx + 2]) << 16) |
               (UInt32(block[idx + 3]) << 8)  |  UInt32(block[idx + 4])
    end
    @inbounds for t in 17:64
        s0 = xor(rotr32(w[t - 15], 7), rotr32(w[t - 15], 18), w[t - 15] >>> 3)
        s1 = xor(rotr32(w[t - 2], 17), rotr32(w[t - 2], 19), w[t - 2] >>> 10)
        w[t] = w[t - 16] + s0 + w[t - 7] + s1
    end
    a, b, c, d, e, f, g, h = ctx.h[1], ctx.h[2], ctx.h[3], ctx.h[4], ctx.h[5], ctx.h[6], ctx.h[7], ctx.h[8]
    @inbounds for t in 1:64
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

function sha256_update!(ctx::Sha256Ctx, data::Vector{UInt8}, n::Int = length(data))
    ctx.total_bits += UInt64(n) * UInt64(8)
    pos = 1
    if ctx.buflen > 0
        need = 64 - ctx.buflen
        take = n < need ? n : need
        @inbounds for k in 1:take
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

function sha256_finish!(ctx::Sha256Ctx)::String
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

function sha256_hex(data::Vector{UInt8})::String
    ctx = Sha256Ctx()
    sha256_update!(ctx, data)
    return sha256_finish!(ctx)
end

sha256_str(s::String)::String = sha256_hex(Vector{UInt8}(codeunits(s)))

function sha256_file(path::String)::String
    ctx = Sha256Ctx()
    chunk = Vector{UInt8}(undef, 65536)
    open(path, "r") do io
        while !eof(io)
            nb = readbytes!(io, chunk, 65536)
            if nb > 0
                sha256_update!(ctx, chunk, nb)
            end
        end
    end
    return sha256_finish!(ctx)
end

function sha256_self_test()
    require(sha256_str("") == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "SHA-256 NIST vector 1 failed")
    require(sha256_str("abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", "SHA-256 NIST vector 2 failed")
    require(sha256_str("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") ==
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1", "SHA-256 NIST vector 3 failed")
end

# ---------------------------------------------------------------------------
# Fast Low-RAM Strict Zero-Float RFC-8259 JSON Parser (pure Base Julia)
# ---------------------------------------------------------------------------
mutable struct StrictJsonParser
    bytes::Vector{UInt8}
    n::Int
    i::Int
end

@inline function skip_ws!(p::StrictJsonParser)
    bytes = p.bytes
    n = p.n
    i = p.i
    @inbounds while i <= n
        b = bytes[i]
        if b == 0x20 || b == 0x09 || b == 0x0d || b == 0x0a
            i += 1
        else
            break
        end
    end
    p.i = i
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
    bytes = p.bytes
    n = p.n
    if p.i > n || bytes[p.i] != 0x22
        fail("JSON expected opening quote")
    end
    start = p.i + 1
    j = start
    has_non_ascii = false
    @inbounds while j <= n
        b = bytes[j]
        if b == 0x22
            p.i = j + 1
            s = String(bytes[start:(j - 1)])
            if has_non_ascii && !isvalid(s)
                fail("JSON invalid UTF-8 sequence in string")
            end
            return s
        elseif b < 0x20
            fail("JSON unescaped control character in string")
        elseif b == 0x5c
            break
        elseif b >= 0x80
            has_non_ascii = true
        end
        j += 1
    end
    # Slow path with escapes
    out = UInt8[]
    if j > start
        append!(out, @view bytes[start:(j - 1)])
    end
    p.i = j
    while p.i <= n
        b = bytes[p.i]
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
            if p.i > n
                fail("JSON truncated escape")
            end
            esc = bytes[p.i]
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
                    if p.i + 1 > n || bytes[p.i] != 0x5c || bytes[p.i + 1] != 0x75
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

function parse_integer!(p::StrictJsonParser)::Integer
    bytes = p.bytes
    n = p.n
    start = p.i
    neg = false
    if bytes[p.i] == 0x2d
        neg = true
        p.i += 1
        if p.i > n
            fail("JSON trailing minus sign")
        end
    end
    dstart = p.i
    if bytes[p.i] == 0x30
        p.i += 1
        if p.i <= n && (0x30 <= bytes[p.i] <= 0x39)
            fail("JSON leading zero in integer")
        end
    elseif 0x31 <= bytes[p.i] <= 0x39
        @inbounds while p.i <= n && (0x30 <= bytes[p.i] <= 0x39)
            p.i += 1
        end
    else
        fail("JSON invalid integer")
    end
    if p.i <= n
        nxt = bytes[p.i]
        if nxt == 0x2e || nxt == 0x65 || nxt == 0x45
            fail("JSON floats and scientific notation are strictly forbidden")
        end
    end
    dig_len = p.i - dstart
    if dig_len > MAX_INT_DIGITS
        fail("JSON integer exceeds maximum digit cap")
    end
    if dig_len <= 18
        acc = Int64(0)
        @inbounds for k in dstart:(p.i - 1)
            acc = acc * Int64(10) + Int64(bytes[k] - 0x30)
        end
        return neg ? -acc : acc
    end
    return parse(BigInt, String(bytes[start:(p.i - 1)]))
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
    if !isvalid(String, bytes)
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
            if idx > 1; write(io, ','); end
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
    @inbounds for i in 1:len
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

function parse_rat(val, label::String)::Rat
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
# Native [U2026] Exact GF(2) Binary-Copy Diagram Engine (UInt128 bitmasks)
# ---------------------------------------------------------------------------
const ONE_R = BigInt(1) // BigInt(1)
const ZERO_R = BigInt(0) // BigInt(1)
const HALF_R = BigInt(1) // BigInt(2)
const MHALF_R = BigInt(-1) // BigInt(2)
const XX = LinVec(-2 => ONE_R)
const SS = LinVec(-3 => ONE_R)
const GOAL = LinVec(-1 => ONE_R)

@inline bit_len(x::UInt128)::Int = x == UInt128(0) ? 0 : (128 - Int(leading_zeros(x)))
@inline bit_cnt(x::UInt128)::Int = Int(count_ones(x))

function check_mask(v, label::String)::UInt128
    require(!(v isa Bool) && (v isa Integer), label * ": expected nonneg int mask")
    bv = BigInt(v)
    require(bv >= 0, label * ": negative mask")
    require(bv < (BigInt(1) << MAX_BIT_WIDTH), label * ": bit-width exceeds cap")
    return UInt128(bv)
end

function check_mask_vec(rows, label::String)::Vector{UInt128}
    require(rows isa Vector, label * ": expected mask list")
    out = Vector{UInt128}(undef, length(rows))
    for i in 1:length(rows)
        out[i] = check_mask(rows[i], label)
    end
    return out
end

function lin(terms::Vector{Tuple{Rat,LinVec}})::LinVec
    out = LinVec()
    for (kf, row) in terms
        if kf == ZERO_R
            continue
        end
        for (i, v) in row
            nv = get(out, i, ZERO_R) + kf * v
            if nv == ZERO_R
                delete!(out, i)
            else
                out[i] = nv
            end
        end
    end
    return out
end

function lin_add(vecs::Vector{LinVec})::LinVec
    out = LinVec()
    for row in vecs
        for (i, v) in row
            nv = get(out, i, ZERO_R) + v
            if nv == ZERO_R
                delete!(out, i)
            else
                out[i] = nv
            end
        end
    end
    return out
end

function lin_diff(a::LinVec, b::LinVec)::LinVec
    out = copy(a)
    for (i, v) in b
        nv = get(out, i, ZERO_R) - v
        if nv == ZERO_R
            delete!(out, i)
        else
            out[i] = nv
        end
    end
    return out
end

function lin_times(k::Rat, a::LinVec)::LinVec
    if k == ZERO_R
        return LinVec()
    end
    out = LinVec()
    for (i, v) in a
        out[i] = k * v
    end
    return out
end

function indices_vec(a::UInt128)::Vector{Int}
    out = Int[]
    x = a
    while x != UInt128(0)
        tz = Int(trailing_zeros(x))
        push!(out, tz)
        x &= (x - UInt128(1))
    end
    return out
end

@inline function reduce_vec(v::UInt128, w::Vector{UInt128})::UInt128
    x = v
    @inbounds for r in w
        if ((x >>> (bit_len(r) - 1)) & UInt128(1)) != UInt128(0)
            x = xor(x, r)
        end
    end
    return x
end

const SPACE_CACHE = Dict{Vector{UInt128},Vector{UInt128}}()

function gf2_space(rows::Vector{UInt128})::Vector{UInt128}
    cached = get(SPACE_CACHE, rows, nothing)
    if cached !== nothing
        return cached
    end
    basis = Dict{Int,UInt128}()
    pivs = Int[]
    for val in rows
        require(bit_len(val) <= MAX_BIT_WIDTH, "space vector out of bit-width bounds")
        v = val
        for pk in pivs
            if ((v >>> pk) & UInt128(1)) != UInt128(0)
                v = xor(v, basis[pk])
            end
        end
        if v != UInt128(0)
            k = bit_len(v) - 1
            for pk in pivs
                old = basis[pk]
                if ((old >>> k) & UInt128(1)) != UInt128(0)
                    basis[pk] = xor(old, v)
                end
            end
            basis[k] = v
            push!(pivs, k)
            sort!(pivs, rev=true)
        end
    end
    res = UInt128[basis[pk] for pk in pivs]
    if length(SPACE_CACHE) < 250000
        SPACE_CACHE[copy(rows)] = res
    end
    return res
end

function gf2_join(w::Vector{UInt128}, v::UInt128)::Vector{UInt128}
    tmp = Vector{UInt128}(undef, length(w) + 1)
    copyto!(tmp, 1, w, 1, length(w))
    tmp[end] = v
    return gf2_space(tmp)
end

@inline function gf2_supp(w::Vector{UInt128})::UInt128
    s = UInt128(0)
    @inbounds for v in w
        s |= v
    end
    return s
end

function gf2_parts(w::Vector{UInt128})::Vector{UInt128}
    blocks = UInt128[]
    for r in w
        block = r
        other = UInt128[]
        for b in blocks
            if (b & r) != UInt128(0)
                block |= b
            else
                push!(other, b)
            end
        end
        push!(other, block)
        blocks = other
    end
    return blocks
end

function gf2_remap(v::UInt128, ii::Vector{Int})::UInt128
    out = UInt128(0)
    @inbounds for j in 1:length(ii)
        if ((v >>> ii[j]) & UInt128(1)) != UInt128(0)
            out |= (UInt128(1) << (j - 1))
        end
    end
    return out
end

function gf2_orth(w::Vector{UInt128}, n::Int)::Vector{UInt128}
    piv = Set{Int}(bit_len(v) - 1 for v in w)
    rows = UInt128[]
    for j in 0:(n - 1)
        if !(j in piv)
            acc = UInt128(1) << j
            for v in w
                if ((v >>> j) & UInt128(1)) != UInt128(0)
                    acc |= (UInt128(1) << (bit_len(v) - 1))
                end
            end
            push!(rows, acc)
        end
    end
    return gf2_space(rows)
end

function lex_gt_mat(a::Vector{Vector{Int}}, b::Vector{Vector{Int}})::Bool
    for i in 1:length(a)
        ai = a[i]; bi = b[i]
        for j in 1:length(ai)
            if ai[j] != bi[j]
                return ai[j] > bi[j]
            end
        end
    end
    return false
end

function basis_histogram(counts::Vector{Vector{Int}})::Vector{Vector{Int}}
    order = length(counts)
    function walk(seq::Vector{Int})::Vector{Vector{Int}}
        if length(seq) == order
            return Vector{Int}[counts[i + 1] for i in seq]
        end
        in_seq = falses(order)
        for x in seq; in_seq[x + 1] = true; end
        best_v = Vector{Vector{Int}}()
        best_zs = Int[]
        first_c = true
        for z in 1:(order - 1)
            if in_seq[z + 1]; continue; end
            cand = Vector{Int}[counts[xor(z, i) + 1] for i in seq]
            if first_c || lex_gt_mat(cand, best_v)
                best_v = cand
                best_zs = Int[z]
                first_c = false
            elseif cand == best_v
                push!(best_zs, z)
            end
        end
        best_res = Vector{Vector{Int}}()
        first_r = true
        for z in best_zs
            nxt = copy(seq)
            for i in seq
                push!(nxt, xor(z, i))
            end
            res = walk(nxt)
            if first_r || lex_gt_mat(res, best_res)
                best_res = res
                first_r = false
            end
        end
        return best_res
    end
    return walk(Int[0])
end

const COMPACT_KEY_CACHE = Dict{Tuple{Vector{UInt128},Vector{String}},String}()

function compact_key(W::Vector{UInt128}, bits::Vector{String})::String
    ck = (W, bits)
    cached = get(COMPACT_KEY_CACHE, ck, nothing)
    if cached !== nothing
        return cached
    end
    n = length(bits)
    dual = 2 * length(W) > n
    cols = dual ? gf2_orth(W, n) : W
    r = length(cols)
    local out::String
    if r >= 5
        found = false
        for (side, code) in (("parallel", W), ("series", gf2_orth(W, n)))
            groups = Dict{UInt128,Vector{Int}}()
            order_cols = UInt128[]
            for i in 0:(n - 1)
                col = UInt128(0)
                for j in 1:length(code)
                    if ((code[j] >>> i) & UInt128(1)) != UInt128(0)
                        col |= (UInt128(1) << (j - 1))
                    end
                end
                if !haskey(groups, col)
                    groups[col] = Int[i]
                    push!(order_cols, col)
                else
                    push!(groups[col], i)
                end
            end
            if all(length(groups[c]) == 1 for c in order_cols)
                continue
            end
            glist = [groups[c] for c in order_cols]
            ii = Int[g[1] for g in glist]
            small = gf2_space(UInt128[gf2_remap(v, ii) for v in code])
            if side == "series"
                small = gf2_orth(small, length(glist))
            end
            labels = String[
                length(g) == 1 ? bits[g[1] + 1] :
                "(" * side * ":" * join(sort(String[bits[idx + 1] for idx in g]), ",") * ")"
                for g in glist
            ]
            out = "C(" * string(n) * "," * side * "," * compact_key(small, labels) * ")"
            found = true
            break
        end
        if !found
            out = "L(" * join(bits, ",") * "|" * join(string.(W), ",") * ")"
        end
    else
        palette = sort(collect(Set(bits)))
        k = length(palette)
        p_idx = Dict{String,Int}(palette[i] => i for i in 1:k)
        counts = [zeros(Int, k) for _ in 1:(1 << r)]
        for j in 0:(n - 1)
            v = 0
            for i in 1:r
                if ((cols[i] >>> j) & UInt128(1)) != UInt128(0)
                    v |= (1 << (i - 1))
                end
            end
            counts[v + 1][p_idx[bits[j + 1]]] += 1
        end
        hist = basis_histogram(counts)
        io = IOBuffer()
        write(io, "K(", string(n), ",", dual ? "1" : "0", ",", string(r), ";")
        write(io, join(palette, ","), ";")
        for row in hist
            write(io, join(string.(row), ","), "|")
        end
        write(io, ")")
        out = String(take!(io))
    end
    if length(COMPACT_KEY_CACHE) < 125000
        COMPACT_KEY_CACHE[(copy(W), copy(bits))] = out
    end
    return out
end

function code_key(w::Vector{UInt128}, colors::Vector{String})::String
    ii = indices_vec(gf2_supp(w))
    bits = String[colors[i + 1] for i in ii]
    W = UInt128[gf2_remap(v, ii) for v in w]
    return compact_key(W, bits)
end

function gf2_flag(w::Vector{UInt128}, v::UInt128)::Tuple{Vector{UInt128},UInt128}
    ws = gf2_space(w)
    vr = reduce_vec(v, ws)
    require(vr != UInt128(0), "posterior has determined output")
    keep = vr
    for b in gf2_parts(ws)
        if (b & vr) != UInt128(0)
            keep |= b
        end
    end
    return (UInt128[r for r in ws if (r & keep) != UInt128(0)], vr)
end

function decode_f(f)::Tuple{Vector{UInt128},UInt128}
    require((f isa Vector) && length(f) == 2, "invalid flag encoding")
    return gf2_flag(check_mask_vec(f[1], "flag.w"), check_mask(f[2], "flag.v"))
end

function gf2_shifted(f::Tuple{Vector{UInt128},UInt128}, n::Int)::Tuple{Vector{UInt128},UInt128}
    w, v = f
    require(n >= 0 && bit_len(gf2_supp(w) | v) + n <= MAX_BIT_WIDTH, "shifted mask exceeds bit-width")
    return (UInt128[r << n for r in w], v << n)
end

function gf2_intersection(w::Vector{UInt128}, z::Vector{UInt128})::Vector{UInt128}
    piv = Dict{Int,Tuple{UInt128,UInt128}}()
    common = UInt128[]
    for a0 in w
        a = a0
        b = reduce_vec(a, z)
        matched = false
        while b != UInt128(0)
            k = bit_len(b) - 1
            if !haskey(piv, k)
                piv[k] = (b, a)
                matched = true
                break
            end
            c, t = piv[k]
            b = xor(b, c)
            a = xor(a, t)
        end
        if !matched
            push!(common, a)
        end
    end
    return gf2_space(common)
end

function pair_mask(v::UInt128)::UInt128
    mask = UInt128(0)
    for i in indices_vec(v)
        mask |= (UInt128(1) << (i >> 1))
    end
    return mask
end

function paired_blocks(w::Vector{UInt128})::Vector{UInt128}
    masks = gf2_parts(gf2_space(w))
    result = UInt128[]
    for b0 in masks
        b = pair_mask(b0)
        other = UInt128[]
        for t in result
            if (b & t) != UInt128(0)
                b |= t
            else
                push!(other, t)
            end
        end
        push!(other, b)
        result = other
    end
    return result
end

function all_perms(arr::Vector{Int})::Vector{Vector{Int}}
    n = length(arr)
    if n <= 1
        return Vector{Int}[copy(arr)]
    end
    out = Vector{Vector{Int}}()
    for i in 1:n
        rest = Int[arr[j] for j in 1:n if j != i]
        for sub in all_perms(rest)
            push!(out, vcat(Int[arr[i]], sub))
        end
    end
    return out
end

function lex_lt_u128(a::Vector{UInt128}, b::Vector{UInt128})::Bool
    la = length(a); lb = length(b)
    m = la < lb ? la : lb
    for i in 1:m
        if a[i] != b[i]
            return a[i] < b[i]
        end
    end
    return la < lb
end

function pair_key(w::Vector{UInt128}, v::Union{UInt128,Nothing} = nothing)::String
    used = indices_vec(pair_mask(gf2_supp(w) | (v === nothing ? UInt128(0) : v)))
    n = length(used)
    require(n <= 6, "pair_key width > 6")
    best_z = UInt128[]
    best_v = UInt128(0)
    has_best = false
    for perm in all_perms(used)
        for flips in 0:((1 << n) - 1)
            @inline function transform(a::UInt128)::UInt128
                out = UInt128(0)
                for j in 0:(n - 1)
                    i = perm[j + 1]
                    pr = (a >>> (2 * i)) & UInt128(3)
                    if ((flips >>> j) & 1) != 0
                        pr = xor(pr, pr >>> 1)
                    end
                    out |= (pr << (2 * j))
                end
                return out
            end
            z = gf2_space(UInt128[transform(a) for a in w])
            vv = v === nothing ? UInt128(0) : reduce_vec(transform(v), z)
            if !has_best || lex_lt_u128(z, best_z) || (z == best_z && vv < best_v)
                best_z = z; best_v = vv; has_best = true
            end
        end
    end
    return v === nothing ? ("P(" * join(string.(best_z), ",") * ")") :
                           ("PR(" * join(string.(best_z), ",") * ";" * string(best_v) * ")")
end

function build_cluster_permutations()::Vector{Vector{UInt128}}
    perms = Vector{Vector{UInt128}}()
    for ex in 0:1, s0 in 0:1, s1 in 0:1, f0 in 0:3, f1 in 0:3
        tbl = Vector{UInt128}(undef, 64)
        for v in 0:63
            image = UInt128(0)
            for j in 0:1
                blk = (v >> (3 * j)) & 7
                c = blk & 1; a = (blk >> 1) & 1; b = blk >> 2
                fl = j == 0 ? f0 : f1
                c = xor(c, xor(a & (fl & 1), b & (fl >> 1)))
                sw = j == 0 ? s0 : s1
                if sw != 0
                    a, b = b, a
                end
                image |= (UInt128(c | (a << 1) | (b << 2)) << (3 * xor(j, ex)))
            end
            tbl[v + 1] = image
        end
        push!(perms, tbl)
    end
    return perms
end

const CLUSTER_PERMS = build_cluster_permutations()
const CLUSTER_KEY_CACHE = Dict{Vector{UInt128},String}()

function cluster_key(w::Vector{UInt128})::String
    cached = get(CLUSTER_KEY_CACHE, w, nothing)
    if cached !== nothing
        return cached
    end
    best = UInt128[]
    has_best = false
    for tbl in CLUSTER_PERMS
        z = gf2_space(UInt128[tbl[Int(v) + 1] for v in w])
        if !has_best || lex_lt_u128(z, best)
            best = z; has_best = true
        end
    end
    out = "CL(" * join(string.(best), ",") * ")"
    CLUSTER_KEY_CACHE[copy(w)] = out
    return out
end

const ALLOWED_KL_TAGS = Set{String}([
    "minor", "column_gain", "klupper", "sub", "pos", "fiberpos",
    "cond", "revcond", "bridge", "conv", "revconv",
    "klpos", "klflag", "shearer", "lift_ineq", "channel_loss",
    "triangle", "noise_gain", "series_gain", "cyc",
    "klself_match", "klself_mix", "klself_ensemble",
])

const ALLOWED_INNER_TAGS = Set{String}([
    "x", "s", "minor", "column_gain", "direct", "usub_multi", "uinfo", "uminfo",
    "sub", "usub", "pos", "fiberpos", "drop", "reflect",
    "cond", "revcond", "ucond", "urevcond", "anycyc",
    "psub", "pcond", "prevcond", "bridge", "pconv", "prevconv",
    "pcyc", "pmatch", "pmix", "conv", "revconv",
    "ensemble", "match", "mix", "cyc", "ucyc", "rotate",
    "shearer", "ushearer", "cluster_sub", "lift_ineq",
    "channel_loss", "triangle", "noise_gain", "series_gain",
])

mutable struct Diagram
    mode::String
    symbols::Dict{String,Int}
    colors::Vector{String}
    special::Vector{String}
    ref::Bool
    kl::Bool
    kl_cap::Union{Rat,Nothing}
    H_cache::Dict{Vector{UInt128},LinVec}
    U_cache::Dict{Vector{UInt128},LinVec}
    R_cache::Dict{Tuple{Vector{UInt128},UInt128},LinVec}
    RU_cache::Dict{Tuple{Vector{UInt128},UInt128},LinVec}
    PH_cache::Dict{Vector{UInt128},LinVec}
    PR_cache::Dict{Tuple{Vector{UInt128},UInt128},LinVec}
    H_override::Union{Function,Nothing}
    R_override::Union{Function,Nothing}
end

function Diagram(mode::String)
    require(mode == "one" || mode == "gen" || mode == "outer" || mode == "inner" || mode == "kl", "invalid Diagram mode")
    cols = mode == "gen" ? String[isodd(i) ? "X" : "Y" for i in 1:256] : fill("X", 256)
    spec = vcat(String["C"], cols)
    return Diagram(
        mode, Dict{String,Int}(), cols, spec, mode == "one", mode == "kl", nothing,
        Dict{Vector{UInt128},LinVec}(), Dict{Vector{UInt128},LinVec}(),
        Dict{Tuple{Vector{UInt128},UInt128},LinVec}(), Dict{Tuple{Vector{UInt128},UInt128},LinVec}(),
        Dict{Vector{UInt128},LinVec}(), Dict{Tuple{Vector{UInt128},UInt128},LinVec}(),
        nothing, nothing,
    )
end

function d_var(m::Diagram, k::String)::LinVec
    sid = get(m.symbols, k, 0)
    if sid == 0
        sid = length(m.symbols) + 1
        m.symbols[k] = sid
    end
    return LinVec(sid => ONE_R)
end

function d_H(m::Diagram, w0::Vector{UInt128})::LinVec
    if m.H_override !== nothing
        return m.H_override(w0)
    end
    w = gf2_space(w0)
    cached = get(m.H_cache, w, nothing)
    if cached !== nothing
        return cached
    end
    out = LinVec[]
    for b in gf2_parts(w)
        z = UInt128[v for v in w if (v & b) != UInt128(0)]
        if m.ref || bit_cnt(b) > 1
            key = code_key(z, m.colors)
            if m.mode == "gen"
                swapped = String[c == "X" ? "Y" : "X" for c in m.colors]
                k2 = code_key(z, swapped)
                if k2 < key; key = k2; end
            end
            push!(out, d_var(m, "H:" * key))
        end
    end
    res = lin_add(out)
    m.H_cache[w] = res
    return res
end

function d_U(m::Diagram, w0::Vector{UInt128})::LinVec
    require(m.mode == "inner", "U requires inner mode")
    w = gf2_space(w0)
    cached = get(m.U_cache, w, nothing)
    if cached !== nothing
        return cached
    end
    p = gf2_space(UInt128[v >>> 1 for v in w])
    local res::LinVec
    if isempty(w)
        res = LinVec()
    elseif UInt128(1) in w
        res = lin_add(LinVec[lin_diff(SS, XX), d_H(m, p)])
    elseif length(w) == 1 && bit_cnt(w[1] >>> 1) == 1
        res = lin_times(HALF_R, SS)
    else
        res = d_var(m, "U:" * code_key(p, m.colors))
    end
    m.U_cache[w] = res
    return res
end

d_h(m::Diagram, f::Tuple{Vector{UInt128},UInt128})::LinVec = lin_diff(d_H(m, gf2_join(f[1], f[2])), d_H(m, f[1]))

function d_R(m::Diagram, f0::Tuple{Vector{UInt128},UInt128})::LinVec
    if m.R_override !== nothing
        return m.R_override(f0)
    end
    w, v = gf2_flag(f0[1], f0[2])
    if isempty(w) && bit_cnt(v) == 1
        return LinVec()
    end
    require(!m.ref, "R forbidden in ref mode")
    ck = (w, v)
    cached = get(m.R_cache, ck, nothing)
    if cached !== nothing
        return cached
    end
    enc_in = Vector{UInt128}(undef, length(w) + 1)
    for i in 1:length(w); enc_in[i] = w[i] << 1; end
    enc_in[end] = (v << 1) | UInt128(1)
    enc = gf2_space(enc_in)
    key = code_key(enc, m.special)
    if m.mode == "gen"
        swapped = vcat(String["C"], String[c == "X" ? "Y" : "X" for c in m.colors])
        k2 = code_key(enc, swapped)
        if k2 < key; key = k2; end
    end
    res = d_var(m, "R:" * key)
    m.R_cache[ck] = res
    return res
end

d_hu(m::Diagram, w::Vector{UInt128}, v::UInt128)::LinVec = lin_diff(d_U(m, gf2_join(w, v)), d_U(m, w))

function d_RU(m::Diagram, w0::Vector{UInt128}, v0::UInt128)::LinVec
    w = gf2_space(w0)
    v = reduce_vec(v0, w)
    require(m.mode == "inner" && v != UInt128(0), "RU invalid")
    ck = (w, v)
    cached = get(m.RU_cache, ck, nothing)
    if cached !== nothing
        return cached
    end
    local res::LinVec
    if UInt128(1) in w
        res = d_R(m, (gf2_space(UInt128[t >>> 1 for t in w]), v >>> 1))
    else
        p = gf2_space(UInt128[t >>> 1 for t in w])
        bare = UInt128[t << 1 for t in p]
        u = reduce_vec(v >>> 1, p) == UInt128(0) ? UInt128(1) : ((v >>> 1) << 1)
        z_in = Vector{UInt128}(undef, length(bare) + 1)
        for i in 1:length(bare); z_in[i] = bare[i] << 1; end
        z_in[end] = (u << 1) | UInt128(1)
        z = gf2_space(z_in)
        res = d_var(m, "RU:" * code_key(z, vcat(String["mark"], m.special)))
    end
    m.RU_cache[ck] = res
    return res
end

function d_PH(m::Diagram, w0::Vector{UInt128})::LinVec
    require(m.mode == "inner", "PH requires inner mode")
    w = gf2_space(w0)
    cached = get(m.PH_cache, w, nothing)
    if cached !== nothing
        return cached
    end
    terms = LinVec[]
    for b in paired_blocks(w)
        z = UInt128[r for r in w if (pair_mask(r) & b) != UInt128(0)]
        if bit_cnt(b) == 1
            idx = Int(trailing_zeros(b))
            push!(terms, d_U(m, UInt128[r >>> (2 * idx) for r in z]))
        else
            push!(terms, d_var(m, "PH:" * pair_key(z)))
        end
    end
    res = lin_add(terms)
    m.PH_cache[w] = res
    return res
end

d_ph(m::Diagram, w::Vector{UInt128}, v::UInt128)::LinVec = lin_diff(d_PH(m, gf2_join(w, v)), d_PH(m, w))

function d_PR(m::Diagram, w0::Vector{UInt128}, v0::UInt128)::LinVec
    w = gf2_space(w0)
    v = reduce_vec(v0, w)
    require(v != UInt128(0), "PR determined output")
    ck = (w, v)
    cached = get(m.PR_cache, ck, nothing)
    if cached !== nothing
        return cached
    end
    used = pair_mask(v)
    for b in paired_blocks(w)
        if (b & used) != UInt128(0)
            used |= b
        end
    end
    z = UInt128[r for r in w if (pair_mask(r) & used) != UInt128(0)]
    local res::LinVec
    if bit_cnt(used) == 1
        i = 2 * Int(trailing_zeros(used))
        res = d_RU(m, UInt128[r >>> i for r in z], v >>> i)
    else
        res = d_var(m, "PR:" * pair_key(z, v))
    end
    m.PR_cache[ck] = res
    return res
end

d_pcost(m::Diagram, f::Tuple{Vector{UInt128},UInt128})::LinVec = lin_diff(d_PR(m, f[1], f[2]), d_ph(m, f[1], f[2]))

function d_pd(m::Diagram, f::Tuple{Vector{UInt128},UInt128}, g::Tuple{Vector{UInt128},UInt128})::LinVec
    w, v = f; z, u = g
    require((pair_mask(gf2_supp(w) | v) & pair_mask(gf2_supp(z) | u)) == UInt128(0), "pd overlapping supports")
    base = gf2_space(vcat(w, z))
    return lin(Tuple{Rat,LinVec}[(ONE_R, d_ph(m, base, xor(v, u))), (MHALF_R, d_ph(m, w, v)), (MHALF_R, d_ph(m, z, u))])
end

function d_distance(m::Diagram, f::Tuple{Vector{UInt128},UInt128}, g::Tuple{Vector{UInt128},UInt128})::LinVec
    w, v = f; z, u = g
    require(((gf2_supp(w) | v) & (gf2_supp(z) | u)) == UInt128(0), "distance overlapping supports")
    base = gf2_space(vcat(w, z))
    return lin(Tuple{Rat,LinVec}[
        (ONE_R, d_H(m, gf2_join(base, xor(v, u)))),
        (-ONE_R, d_H(m, base)),
        (MHALF_R, d_h(m, f)),
        (MHALF_R, d_h(m, g)),
    ])
end

function d_cost(m::Diagram, f::Tuple{Vector{UInt128},UInt128})::LinVec
    if m.kl
        return lin_add(LinVec[lin_times(BigInt(2) // BigInt(1), d_R(m, f)), d_h(m, f)])
    end
    return lin_diff(d_R(m, f), d_h(m, f))
end

function d_cyclic(H_fn::Function, w::Vector{UInt128}, v::UInt128, k::Vector{UInt128})::Tuple{LinVec,LinVec}
    require(length(w) == length(k) + 1 && all(reduce_vec(a, w) == UInt128(0) for a in k) && reduce_vec(v, w) != UInt128(0),
            "cyclic preconditions failed")
    b = UInt128(0)
    for t in w
        if reduce_vec(t, k) != UInt128(0)
            b = t; break
        end
    end
    sides = lin_add(LinVec[H_fn(gf2_join(k, v)), H_fn(gf2_join(k, xor(v, b)))])
    top = H_fn(gf2_join(w, v))
    hk = H_fn(k)
    x = lin(Tuple{Rat,LinVec}[(ONE_R, sides), (-ONE_R, top), (-ONE_R, hk)])
    s = lin(Tuple{Rat,LinVec}[(BigInt(2) // BigInt(1), H_fn(w)), (ONE_R, sides), (BigInt(-2) // BigInt(1), top), (BigInt(-2) // BigInt(1), hk)])
    return (x, s)
end

function d_cluster_entropy(m::Diagram, w0::Vector{UInt128})::LinVec
    require(m.mode == "inner", "cluster_entropy requires inner mode")
    w = gf2_space(w0)
    require((gf2_supp(w) >>> 6) == UInt128(0), "cluster_entropy width > 6")
    if all(((r & UInt128(7)) == UInt128(0)) || ((r & UInt128(56)) == UInt128(0)) for r in w)
        return lin_add(LinVec[
            d_U(m, UInt128[r for r in w if (r & UInt128(7)) != UInt128(0)]),
            d_U(m, UInt128[r >>> 3 for r in w if (r & UInt128(56)) != UInt128(0)]),
        ])
    end
    return d_var(m, "CL:" * cluster_key(w))
end

function d_substituted_inequality(m::Diagram, input_flag, name)::LinVec
    f = decode_f(input_flag)
    require((name isa Vector) && length(name) >= 1 && (name[1] isa String), "lift_ineq invalid inner name")
    inner_tag = name[1]
    require(inner_tag in ("minor", "column_gain", "pos", "direct", "sub",
                          "channel_loss", "triangle", "noise_gain", "series_gain", "fiberpos"),
            "lift_ineq disallowed inner tag: " * inner_tag)
    width = bit_len(gf2_supp(f[1]) | f[2])
    if m.mode == "gen"
        width += (width & 1)
    end

    function lift(rows::Vector{UInt128}, output::UInt128 = UInt128(0))
        active = indices_vec(gf2_supp(rows) | output)
        copies = Dict{Int,Tuple{Vector{UInt128},UInt128}}(j => gf2_shifted(f, width * j) for j in active)
        lbl_rows = UInt128[]
        for j in active
            append!(lbl_rows, copies[j][1])
        end
        labels = gf2_space(lbl_rows)
        function vector_sum(r::UInt128)::UInt128
            acc = UInt128(0)
            for j in indices_vec(r)
                acc += copies[j][2]
            end
            return acc
        end
        top = gf2_space(vcat(labels, UInt128[vector_sum(r) for r in rows]))
        return (labels, top, vector_sum(output))
    end

    function entropy(w0::Vector{UInt128})::LinVec
        w = gf2_space(w0)
        labels, top, _ = lift(w)
        return lin(Tuple{Rat,LinVec}[(ONE_R, d_H(m, top)), (-ONE_R, d_H(m, labels)), (BigInt(-length(w)) // BigInt(1), d_h(m, f))])
    end

    function potential(g::Tuple{Vector{UInt128},UInt128})::LinVec
        _, w, v = lift(g[1], g[2])
        val_fn(st) = m.kl ? lin_add(LinVec[d_cost(m, st), d_h(m, st)]) : d_R(m, st)
        return lin_diff(val_fn((w, v)), val_fn(f))
    end

    child = Diagram("outer")
    child.H_override = entropy
    child.R_override = potential
    return d_row(child, name, ZERO_R, Tuple{Rat,Rat}[], false)
end

function d_row(m::Diagram, name, c::Rat, ab::Vector{Tuple{Rat,Rat}}, enforce_policy::Bool = true)::LinVec
    require((name isa Vector) && length(name) >= 1 && (name[1] isa String), "malformed row spec")
    tag = name[1]
    n_args = length(name) - 1
    if enforce_policy
        if m.mode == "kl"
            require(tag in ALLOWED_KL_TAGS, "Disallowed tag in kl mode: " * tag)
        elseif m.mode == "inner"
            require(tag in ALLOWED_INNER_TAGS, "Disallowed tag in inner mode: " * tag)
        end
    end
    if startswith(tag, "klself_")
        sub_t = tag[8:end]
        require(m.mode == "kl" && (sub_t == "match" || sub_t == "mix" || sub_t == "ensemble"), "Invalid klself tag: " * tag)
        require(m.kl_cap !== nothing && m.kl_cap > ZERO_R, "kl_cap must be strictly positive")
        new_name = Any[sub_t]
        for i in 2:length(name); push!(new_name, name[i]); end
        return d_row(m, new_name, m.kl_cap, ab, false)
    elseif tag == "shearer" || tag == "ushearer"
        require(n_args == 2, tag * ": arity")
        k = gf2_space(check_mask_vec(name[2], tag * ".k"))
        forms = check_mask_vec(name[3], tag * ".forms")
        top = gf2_space(vcat(k, forms))
        require(2 <= length(forms) <= 64 && length(top) == length(k) + length(forms), tag * ": independence failed")
        H_fn = tag == "ushearer" ? (w -> d_U(m, w)) : (w -> d_H(m, w))
        terms = Tuple{Rat,LinVec}[]
        for j in 1:length(forms)
            sub_f = UInt128[forms[i] for i in 1:length(forms) if i != j]
            push!(terms, (ONE_R, H_fn(gf2_space(vcat(k, sub_f)))))
        end
        push!(terms, (BigInt(1 - length(forms)) // BigInt(1), H_fn(top)))
        push!(terms, (-ONE_R, H_fn(k)))
        return lin(terms)
    elseif tag == "cluster_sub"
        require(n_args == 2, "cluster_sub: arity")
        w = gf2_space(check_mask_vec(name[2], "cluster_sub.w"))
        z = gf2_space(check_mask_vec(name[3], "cluster_sub.z"))
        return lin(Tuple{Rat,LinVec}[
            (ONE_R, d_cluster_entropy(m, w)), (ONE_R, d_cluster_entropy(m, z)),
            (-ONE_R, d_cluster_entropy(m, gf2_intersection(w, z))),
            (-ONE_R, d_cluster_entropy(m, gf2_space(vcat(w, z)))),
        ])
    elseif tag == "lift_ineq"
        require(n_args == 2, "lift_ineq: arity")
        return d_substituted_inequality(m, name[2], name[3])
    elseif tag == "channel_loss"
        require(n_args == 5, "channel_loss: arity")
        w = gf2_space(check_mask_vec(name[2], "channel_loss.w"))
        v = check_mask(name[3], "channel_loss.v")
        k = gf2_space(check_mask_vec(name[4], "channel_loss.k"))
        shift = check_mask(name[5], "channel_loss.shift")
        z, u = decode_f(name[6])
        require(all(reduce_vec(r, w) == UInt128(0) for r in k) && reduce_vec(shift, w) == UInt128(0) && reduce_vec(v, w) != UInt128(0),
                "channel_loss subspace preconditions")
        require(((gf2_supp(w) | v | shift) & (gf2_supp(z) | u)) == UInt128(0), "channel_loss noise support overlap")
        fine = (w, v); coarse = (k, xor(v, shift))
        noisy(fi) = (gf2_space(vcat(fi[1], z)), xor(fi[2], u))
        return lin(Tuple{Rat,LinVec}[
            (ONE_R, d_h(m, coarse)), (-ONE_R, d_h(m, fine)),
            (-ONE_R, d_h(m, noisy(coarse))), (ONE_R, d_h(m, noisy(fine))),
        ])
    elseif tag == "triangle" || tag == "noise_gain" || tag == "series_gain"
        require(n_args == 3, tag * ": arity")
        f0 = decode_f(name[2]); g0 = decode_f(name[3]); h0 = decode_f(name[4])
        copies = Vector{Tuple{Vector{UInt128},UInt128}}(undef, 3)
        offset = 0
        for (idx_z, zz) in enumerate((f0, g0, h0))
            copies[idx_z] = gf2_shifted(zz, offset)
            offset += bit_len(gf2_supp(zz[1]) | zz[2])
            if m.mode == "gen"; offset += (offset & 1); end
        end
        f, g, h_f = copies[1], copies[2], copies[3]
        if tag == "triangle"
            return lin(Tuple{Rat,LinVec}[(ONE_R, d_distance(m, f, g)), (ONE_R, d_distance(m, g, h_f)), (-ONE_R, d_distance(m, f, h_f))])
        end
        function combine(p, q)
            if tag == "noise_gain"
                return (gf2_space(vcat(p[1], q[1])), xor(p[2], q[2]))
            end
            return (gf2_join(gf2_space(vcat(p[1], q[1])), xor(p[2], q[2])), p[2])
        end
        left = combine(f, g); right = combine(g, h_f); total = combine(left, h_f)
        row = lin(Tuple{Rat,LinVec}[(ONE_R, d_h(m, left)), (ONE_R, d_h(m, right)), (-ONE_R, d_h(m, g)), (-ONE_R, d_h(m, total))])
        return tag == "noise_gain" ? row : lin_times(-ONE_R, row)
    elseif tag == "x" || tag == "s"
        require(m.mode == "inner", tag * ": requires inner mode")
        return tag == "x" ? XX : SS
    elseif tag == "minor" || tag == "column_gain"
        w = gf2_space(check_mask_vec(name[2], tag * ".w"))
        full = gf2_supp(w)
        function restrict(mask::UInt128, shorten::Bool)::Vector{UInt128}
            if shorten
                idxs = reverse(indices_vec(mask))
                return gf2_intersection(w, UInt128[UInt128(1) << i for i in idxs])
            end
            return gf2_space(UInt128[r & mask for r in w])
        end
        if tag == "minor"
            require(n_args == 2, "minor: arity")
            cut = check_mask(name[3], "minor.cut")
            require((cut & ~full) == UInt128(0), "minor cut outside support")
            return lin(Tuple{Rat,LinVec}[(ONE_R, d_H(m, w)), (-ONE_R, d_H(m, restrict(cut, true))), (-ONE_R, d_H(m, restrict(xor(full, cut), false)))])
        end
        require(n_args == 4, "column_gain: arity")
        direction = name[3]
        mask = check_mask(name[4], "column_gain.mask")
        j = parse_bounded_int(name[5], 0, MAX_BIT_WIDTH - 1, "column_gain.j")
        bit = UInt128(1) << j
        require((direction == "delete" || direction == "contract") && (full & bit) != UInt128(0), "column_gain direction/bit")
        require((mask & ~full) == UInt128(0) && (mask & bit) == UInt128(0), "column_gain mask")
        shorten = (direction == "contract")
        small = restrict(mask, shorten)
        ext = restrict(mask | bit, shorten)
        large = restrict(xor(full, bit), shorten)
        step = shorten ? 1 : 0
        require(length(ext) == length(small) + step && length(w) == length(large) + step, "column_gain rank step")
        return lin(Tuple{Rat,LinVec}[(ONE_R, d_H(m, ext)), (-ONE_R, d_H(m, small)), (ONE_R, d_H(m, large)), (-ONE_R, d_H(m, w))])
    elseif tag == "klupper"
        require(m.mode == "kl" && n_args == 2, "klupper invalid")
        w, v = decode_f(name[2])
        rep = check_mask(name[3], "klupper.rep")
        require(reduce_vec(v, w) != UInt128(0) && reduce_vec(xor(rep, v), w) == UInt128(0), "klupper rep invalid")
        return lin(Tuple{Rat,LinVec}[(ONE_R, d_H(m, UInt128[rep])), (-ONE_R, d_h(m, (w, v))), (-ONE_R, d_R(m, (w, v)))])
    elseif tag == "direct"
        require((m.mode == "outer" || m.mode == "inner" || m.mode == "gen") && n_args == 2, "direct invalid")
        f_raw = name[2]
        require((f_raw isa Vector) && length(f_raw) == 2, "direct flag")
        w = gf2_space(check_mask_vec(f_raw[1], "direct.w"))
        v = check_mask(f_raw[2], "direct.v")
        rep = check_mask(name[3], "direct.rep")
        require(reduce_vec(v, w) != UInt128(0) && reduce_vec(xor(rep, v), w) == UInt128(0), "direct rep invalid")
        return lin_diff(lin_times(BigInt(2) // BigInt(1), d_H(m, UInt128[rep])), d_R(m, (w, v)))
    elseif tag == "usub_multi"
        require(m.mode == "inner" && n_args == 1 && (name[2] isa Vector), "usub_multi invalid")
        blocks = [gf2_space(check_mask_vec(blk, "usub_multi.blk")) for blk in name[2]]
        require(1 <= length(blocks) <= 33, "usub_multi block count")
        all_v = UInt128[]
        for blk in blocks; append!(all_v, blk); end
        top = gf2_space(all_v)
        require(length(top) == sum(length(b) for b in blocks), "usub_multi independence")
        return lin_diff(lin_add(LinVec[d_U(m, blk) for blk in blocks]), d_U(m, top))
    elseif tag == "uinfo"
        require(m.mode == "inner" && n_args == 2 && (name[3] isa Vector), "uinfo invalid")
        w = gf2_space(check_mask_vec(name[2], "uinfo.w"))
        blocks = [gf2_space(check_mask_vec(b, "uinfo.b")) for b in name[3]]
        require(!(UInt128(1) in w) && !isempty(blocks), "uinfo blocks")
        used = UInt128(0)
        all_v = UInt128[]
        for b in blocks
            mask = gf2_supp(b) >>> 1
            require(mask != UInt128(0) && (used & mask) == UInt128(0) && !(UInt128(1) in b), "uinfo disjoint")
            used |= mask
            append!(all_v, b)
        end
        total = gf2_space(all_v)
        require(all(reduce_vec(v, total) == UInt128(0) for v in w), "uinfo containment")
        info_fn(z) = lin_diff(d_U(m, z), d_H(m, gf2_space(UInt128[v >>> 1 for v in z])))
        return lin_diff(lin_add(LinVec[info_fn(b) for b in blocks]), info_fn(w))
    elseif tag == "uminfo"
        require(m.mode == "inner" && n_args == 1, "uminfo invalid")
        w = gf2_space(check_mask_vec(name[2], "uminfo.w"))
        require(!(UInt128(1) in w), "uminfo 1 in w")
        proj = gf2_space(UInt128[v >>> 1 for v in w])
        cnt = bit_cnt(gf2_supp(proj))
        return lin(Tuple{Rat,LinVec}[(BigInt(cnt) // BigInt(2), SS), (ONE_R, d_H(m, proj)), (-ONE_R, d_U(m, w))])
    elseif tag == "sub" || tag == "usub"
        require(n_args == 2, tag * ": arity")
        w = gf2_space(check_mask_vec(name[2], tag * ".w"))
        z = gf2_space(check_mask_vec(name[3], tag * ".z"))
        H_fn = tag == "usub" ? (x -> d_U(m, x)) : (x -> d_H(m, x))
        return lin(Tuple{Rat,LinVec}[(ONE_R, H_fn(w)), (ONE_R, H_fn(z)), (-ONE_R, H_fn(gf2_intersection(w, z))), (-ONE_R, H_fn(gf2_space(vcat(w, z))))])
    elseif tag == "pos"
        require(!m.ref && n_args == 1, "pos invalid")
        return d_H(m, gf2_space(check_mask_vec(name[2], "pos.w")))
    elseif tag == "fiberpos"
        require(!m.ref && n_args == 2, "fiberpos invalid")
        f_raw = name[2]
        require((f_raw isa Vector) && length(f_raw) == 2, "fiberpos flag")
        f = (gf2_space(check_mask_vec(f_raw[1], "fiberpos.w")), check_mask(f_raw[2], "fiberpos.v"))
        mat = gf2_space(check_mask_vec(name[3], "fiberpos.m"))
        width = bit_len(gf2_supp(f[1]) | f[2])
        if m.mode == "gen"; width += (width & 1); end
        n_cp = bit_len(gf2_supp(mat))
        copies = [gf2_shifted(f, width * j) for j in 0:(n_cp - 1)]
        lbl_rows = UInt128[]
        for cp in copies; append!(lbl_rows, cp[1]); end
        labels = gf2_space(lbl_rows)
        top_rows = UInt128[]
        for r in mat
            acc = UInt128(0)
            for j in indices_vec(r)
                acc += copies[j + 1][2]
            end
            push!(top_rows, acc)
        end
        top = gf2_space(vcat(labels, top_rows))
        return lin(Tuple{Rat,LinVec}[(ONE_R, d_H(m, top)), (-ONE_R, d_H(m, labels)), (BigInt(-length(mat)) // BigInt(1), d_h(m, f))])
    elseif tag == "drop"
        require(n_args == 1, "drop: arity")
        w = gf2_space(check_mask_vec(name[2], "drop.w"))
        require(!(UInt128(1) in w), "drop 1 in w")
        return lin_diff(d_U(m, w), d_H(m, gf2_space(UInt128[v >>> 1 for v in w])))
    elseif tag == "reflect"
        require(n_args == 2 && (name[3] isa Vector), "reflect: arity")
        w = gf2_space(check_mask_vec(name[2], "reflect.w"))
        blocks = [gf2_space(check_mask_vec(t, "reflect.b")) for t in name[3]]
        all_v = UInt128[]
        for z in blocks; append!(all_v, z); end
        require(gf2_space(all_v) == w && sum(length(z) for z in blocks) == length(w), "reflect partition")
        flip(z) = gf2_space(UInt128[xor(v, UInt128(bit_cnt(v >>> 1) & 1)) for v in z])
        q = flip(w)
        terms = Tuple{Rat,LinVec}[]
        for z in blocks
            push!(terms, (ONE_R, d_U(m, z)))
            push!(terms, (ONE_R, d_U(m, flip(z))))
        end
        push!(terms, (-ONE_R, d_U(m, gf2_intersection(w, q))))
        push!(terms, (-ONE_R, d_U(m, gf2_space(vcat(w, q)))))
        return lin(terms)
    elseif tag == "cond" || tag == "revcond"
        require(n_args == 4, tag * ": arity")
        w = gf2_space(check_mask_vec(name[2], tag * ".w"))
        v = check_mask(name[3], tag * ".v")
        z = gf2_space(check_mask_vec(name[4], tag * ".z"))
        shift = check_mask(name[5], tag * ".shift")
        require(all(reduce_vec(t, w) == UInt128(0) for t in z) && reduce_vec(shift, w) == UInt128(0) && reduce_vec(v, w) != UInt128(0),
                tag * ": preconditions")
        f = (w, v); g = (z, xor(v, shift))
        loss = lin_diff(d_h(m, g), d_h(m, f))
        dr = lin_diff(d_R(m, g), d_R(m, f))
        if m.kl
            return tag == "cond" ? lin_times(-ONE_R, dr) : lin_add(LinVec[dr, loss])
        end
        return tag == "cond" ? dr : lin_diff(lin_times(BigInt(2) // BigInt(1), loss), dr)
    elseif tag == "ucond" || tag == "urevcond"
        require(n_args == 4, tag * ": arity")
        w = gf2_space(check_mask_vec(name[2], tag * ".w"))
        v = check_mask(name[3], tag * ".v")
        z = gf2_space(check_mask_vec(name[4], tag * ".z"))
        shift = check_mask(name[5], tag * ".shift")
        require(all(reduce_vec(t, w) == UInt128(0) for t in z) && reduce_vec(shift, w) == UInt128(0) && reduce_vec(v, w) != UInt128(0),
                tag * ": preconditions")
        dr = lin_diff(d_RU(m, z, xor(v, shift)), d_RU(m, w, v))
        loss = lin_diff(d_hu(m, z, xor(v, shift)), d_hu(m, w, v))
        return tag == "ucond" ? dr : lin_diff(lin_times(BigInt(2) // BigInt(1), loss), dr)
    elseif tag == "anycyc"
        require(n_args == 4, "anycyc: arity")
        w = gf2_space(check_mask_vec(name[2], "anycyc.w"))
        v = check_mask(name[3], "anycyc.v")
        k = gf2_space(check_mask_vec(name[4], "anycyc.k"))
        idx = parse_bounded_int(name[5], 0, length(ab) - 1, "anycyc.i")
        x, s = d_cyclic(u -> d_U(m, u), w, v, k)
        aa, bb = ab[idx + 1]
        return lin(Tuple{Rat,LinVec}[(aa, x), (bb, s), (ONE_R, d_RU(m, w, v)), (-ONE_R, d_hu(m, w, v)), (-ONE_R, GOAL)])
    elseif tag == "psub"
        require(n_args == 2, "psub: arity")
        w = gf2_space(check_mask_vec(name[2], "psub.w"))
        z = gf2_space(check_mask_vec(name[3], "psub.z"))
        return lin(Tuple{Rat,LinVec}[(ONE_R, d_PH(m, w)), (ONE_R, d_PH(m, z)), (-ONE_R, d_PH(m, gf2_intersection(w, z))), (-ONE_R, d_PH(m, gf2_space(vcat(w, z))))])
    elseif tag == "pcond" || tag == "prevcond"
        require(n_args == 4, tag * ": arity")
        w = gf2_space(check_mask_vec(name[2], tag * ".w"))
        v = check_mask(name[3], tag * ".v")
        z = gf2_space(check_mask_vec(name[4], tag * ".z"))
        shift = check_mask(name[5], tag * ".shift")
        require(all(reduce_vec(t, w) == UInt128(0) for t in z) && reduce_vec(shift, w) == UInt128(0) && reduce_vec(v, w) != UInt128(0),
                tag * ": preconditions")
        dr = lin_diff(d_PR(m, z, xor(v, shift)), d_PR(m, w, v))
        loss = lin_diff(d_ph(m, z, xor(v, shift)), d_ph(m, w, v))
        return tag == "pcond" ? dr : lin_diff(lin_times(BigInt(2) // BigInt(1), loss), dr)
    elseif tag == "bridge"
        require(n_args == 2, "bridge: arity")
        f = decode_f(name[2]); g = decode_f(name[3])
        w, v = f; k, u = g
        common = gf2_space(vcat(w, k, UInt128[xor(u, v)]))
        require(reduce_vec(u, common) != UInt128(0), "bridge u determined")
        same = d_h(m, (common, u))
        if m.kl
            return lin(Tuple{Rat,LinVec}[(ONE_R, d_R(m, g)), (-ONE_R, d_R(m, f)), (ONE_R, d_h(m, g)), (-ONE_R, same)])
        end
        return lin(Tuple{Rat,LinVec}[(ONE_R, d_R(m, g)), (-ONE_R, d_R(m, f)), (BigInt(2) // BigInt(1), d_h(m, f)), (BigInt(-2) // BigInt(1), same)])
    elseif tag == "pconv" || tag == "prevconv"
        require(n_args == 2, tag * ": arity")
        f = (gf2_space(check_mask_vec(name[2][1], tag * ".f.w")), check_mask(name[2][2], tag * ".f.v"))
        g = (gf2_space(check_mask_vec(name[3][1], tag * ".g.w")), check_mask(name[3][2], tag * ".g.v"))
        d_pd(m, f, g)
        z = (gf2_space(vcat(f[1], g[1])), xor(f[2], g[2]))
        gain = lin_diff(d_ph(m, z[1], z[2]), d_ph(m, f[1], f[2]))
        dr = lin_diff(d_PR(m, z[1], z[2]), d_PR(m, f[1], f[2]))
        return tag == "prevconv" ? dr : lin_diff(lin_times(BigInt(2) // BigInt(1), gain), dr)
    elseif tag == "pcyc"
        require(n_args == 4, "pcyc: arity")
        w = gf2_space(check_mask_vec(name[2], "pcyc.w"))
        v = check_mask(name[3], "pcyc.v")
        k = gf2_space(check_mask_vec(name[4], "pcyc.k"))
        idx = parse_bounded_int(name[5], 0, length(ab) - 1, "pcyc.i")
        x, s = d_cyclic(u -> d_PH(m, u), w, v, k)
        aa, bb = ab[idx + 1]
        return lin(Tuple{Rat,LinVec}[(aa, x), (bb, s), (ONE_R, d_pcost(m, (w, v))), (-ONE_R, GOAL)])
    elseif tag == "pmatch" || tag == "pmix"
        f = (gf2_space(check_mask_vec(name[2][1], tag * ".f.w")), check_mask(name[2][2], tag * ".f.v"))
        n = 2 * bit_len(pair_mask(gf2_supp(f[1]) | f[2]))
        df = d_pd(m, f, gf2_shifted(f, n))
        if tag == "pmatch"
            return lin(Tuple{Rat,LinVec}[(c, df), (ONE_R, d_pcost(m, f)), (-ONE_R, GOAL)])
        end
        require(n_args == 3, "pmix: arity")
        g = (gf2_space(check_mask_vec(name[3][1], "pmix.g.w")), check_mask(name[3][2], "pmix.g.v"))
        p = parse_rat(name[4], "pmix.p")
        require(ZERO_R < p && p < ONE_R, "pmix.p out of (0,1)")
        q = ONE_R - p
        ng = 2 * bit_len(pair_mask(gf2_supp(g[1]) | g[2]))
        dg = d_pd(m, g, gf2_shifted(g, ng))
        return lin(Tuple{Rat,LinVec}[
            (p, d_pcost(m, f)), (q, d_pcost(m, g)),
            (c * p * p, df), (c * (BigInt(2) // BigInt(1)) * p * q, d_pd(m, f, gf2_shifted(g, n))),
            (c * q * q, dg), (-ONE_R, GOAL),
        ])
    elseif tag == "conv" || tag == "revconv"
        require(n_args == 2, tag * ": arity")
        f = decode_f(name[2]); g = decode_f(name[3])
        require(((gf2_supp(f[1]) | f[2]) & (gf2_supp(g[1]) | g[2])) == UInt128(0), tag * ": overlapping supports")
        z = (gf2_space(vcat(f[1], g[1])), xor(f[2], g[2]))
        gain = lin_diff(d_h(m, z), d_h(m, f))
        dr = lin_diff(d_R(m, z), d_R(m, f))
        if m.kl
            return tag == "conv" ? lin_times(-ONE_R, dr) : lin_add(LinVec[dr, gain])
        end
        return tag == "conv" ? lin_diff(lin_times(BigInt(2) // BigInt(1), gain), dr) : dr
    elseif tag == "klpos" || tag == "klflag"
        require(m.kl, tag * ": requires kl mode")
        f = decode_f(name[2])
        if tag == "klpos"
            require(n_args == 1, "klpos: arity")
            return d_R(m, f)
        end
        require(n_args == 4, "klflag: arity")
        z = gf2_space(check_mask_vec(name[3], "klflag.larger"))
        idx = parse_bounded_int(name[4], 0, MAX_BIT_WIDTH - 1, "klflag.idx")
        shift = check_mask(name[5], "klflag.shift")
        w, v = f
        require(all(reduce_vec(t, z) == UInt128(0) for t in w) && reduce_vec(v, z) != UInt128(0) && reduce_vec(shift, z) == UInt128(0),
                "klflag preconditions")
        u = xor(v, shift)
        require(((u >>> idx) & UInt128(1)) != UInt128(0), "klflag idx bit")
        k = gf2_intersection(z, gf2_space(UInt128[UInt128(1) << j for j in indices_vec(gf2_supp(z)) if j != idx]))
        return lin(Tuple{Rat,LinVec}[(ONE_R, d_h(m, (k, u))), (-ONE_R, d_h(m, (z, u))), (-ONE_R, d_R(m, f))])
    elseif tag == "ensemble"
        require(n_args == 1 && (name[2] isa Vector) && !isempty(name[2]), "ensemble: arity")
        fams = Tuple{Tuple{Vector{UInt128},UInt128},Rat}[(decode_f(item[1]), parse_rat(item[2], "ensemble.p")) for item in name[2]]
        require(all(p > ZERO_R for (_, p) in fams) && sum(p for (_, p) in fams) == ONE_R, "ensemble weights")
        terms = Tuple{Rat,LinVec}[(-ONE_R, GOAL)]
        for (f, p) in fams
            push!(terms, (p, d_cost(m, f)))
            n = bit_len(gf2_supp(f[1]) | f[2])
            for (g, q) in fams
                push!(terms, (c * p * q, d_distance(m, f, gf2_shifted(g, n))))
            end
        end
        return lin(terms)
    elseif tag == "match" || tag == "mix"
        require(n_args >= 2, tag * ": arity")
        f = decode_f(name[2]); g = decode_f(name[3])
        duplicate(z) = gf2_shifted(z, bit_len(gf2_supp(z[1]) | z[2]))
        if tag == "match"
            require(n_args == 2 && f == g, "match requires f == g")
            require(!(isempty(f[1]) && bit_cnt(f[2]) == 1), "Forbidden trivial self-match tautology")
            return lin(Tuple{Rat,LinVec}[(c, d_distance(m, f, duplicate(f))), (ONE_R, d_cost(m, f)), (-ONE_R, GOAL)])
        end
        require(n_args == 3, "mix: arity")
        p = parse_rat(name[4], "mix.p")
        require(ZERO_R < p && p < ONE_R, "mix.p out of (0,1)")
        q = ONE_R - p
        return lin(Tuple{Rat,LinVec}[
            (p, d_cost(m, f)), (q, d_cost(m, g)),
            (c * p * p, d_distance(m, f, duplicate(f))),
            (c * (BigInt(2) // BigInt(1)) * p * q, d_distance(m, f, g)),
            (c * q * q, d_distance(m, g, duplicate(g))),
            (-ONE_R, GOAL),
        ])
    elseif tag == "cyc" || tag == "ucyc"
        require(n_args == 4, tag * ": arity")
        w = gf2_space(check_mask_vec(name[2], tag * ".w"))
        v = check_mask(name[3], tag * ".v")
        k = gf2_space(check_mask_vec(name[4], tag * ".k"))
        idx = parse_bounded_int(name[5], 0, length(ab) - 1, tag * ".i")
        local f::Tuple{Vector{UInt128},UInt128}
        local H_fn::Function
        if tag == "ucyc"
            require((UInt128(1) in w) && !(UInt128(1) in k), "ucyc 1-bit check")
            f = (gf2_space(UInt128[t >>> 1 for t in w]), v >>> 1)
            H_fn = u -> d_U(m, u)
        else
            f = (w, v)
            H_fn = u -> d_H(m, u)
        end
        x, s = d_cyclic(H_fn, w, v, k)
        aa, bb = ab[idx + 1]
        return lin(Tuple{Rat,LinVec}[(aa, x), (bb, s), (ONE_R, d_cost(m, f)), (-ONE_R, GOAL)])
    elseif tag == "rotate"
        require(m.mode == "inner" && n_args == 1, "rotate invalid")
        idx = parse_bounded_int(name[2], 0, length(ab) - 1, "rotate.i")
        aa, bb = ab[idx + 1]
        return lin(Tuple{Rat,LinVec}[(ONE_R + bb, XX), ((ONE_R + aa + bb) * HALF_R, SS), (-ONE_R, GOAL)])
    else
        fail("Unsupported or disallowed row tag: " * tag)
    end
end

d_primary(m::Diagram)::LinVec = d_H(m, UInt128[UInt128(3)])

function check_elementary_identities()
    m = Diagram("one")
    m.colors = String[string(i) for i in 0:255]
    a = UInt128(1); b = UInt128(2); c = UInt128(4); d = UInt128(8)
    p = xor(a, b); q = xor(c, d); r = xor(a, c); s = xor(xor(a, b), xor(c, d))
    cmi = d_row(m, Any["sub", Any[Int(x) for x in gf2_space(UInt128[p, s])], Any[Int(x) for x in gf2_space(UInt128[r, s])]], ZERO_R, Tuple{Rat,Rat}[], false)
    prim = lin(Tuple{Rat,LinVec}[
        (ONE_R, d_distance(m, (UInt128[], p), (UInt128[], q))),
        (ONE_R, d_distance(m, (UInt128[p], a), (UInt128[q], c))),
        (ONE_R, cmi),
        (-ONE_R, d_distance(m, (UInt128[], a), (UInt128[], c))),
        (-ONE_R, d_distance(m, (UInt128[], b), (UInt128[], d))),
    ])
    require(isempty(prim), "Four-input elementary identity failed")
    require((BigInt(14) // BigInt(16)) < ONE_R, "Elementary contraction 14/16 < 1 failed")

    mi = Diagram("inner")
    refl = d_row(mi, Any["reflect", Any[4, 2], Any[Any[4], Any[2]]], ZERO_R, Tuple{Rat,Rat}[])
    cond = d_row(mi, Any["drop", Any[6]], ZERO_R, Tuple{Rat,Rat}[])
    require(lin_add(LinVec[refl, cond]) == lin(Tuple{Rat,LinVec}[(ONE_R, XX), (ONE_R, SS), (-ONE_R, d_H(mi, UInt128[UInt128(3)]))]),
            "Inner reflection+drop identity failed")

    typed = Diagram("gen")
    two_copies = d_row(typed, Any["fiberpos", Any[Any[], 1], Any[3]], ZERO_R, Tuple{Rat,Rat}[], false)
    require(two_copies == d_H(typed, UInt128[UInt128(5)]) && two_copies != d_H(typed, UInt128[UInt128(3)]),
            "Typed fiberpos parity check failed")
end

function verify_identity_rows(entry, row_vecs::Vector{LinVec}, expected::LinVec)::Int
    tag = get_req(entry, "id", "entry")
    den_s = get_req(entry, "weight_denominator", tag)
    weights = get_req(entry, "weights", tag)
    require((weights isa Vector) && !isempty(weights), tag * ": empty weights")
    denominator_v = parse_strict_uint_str(den_s, tag * ".weight_denominator", false)
    require(length(row_vecs) == length(weights), tag * ": row_vecs length mismatch")

    totals = Dict{Int,Dict{BigInt,BigInt}}()
    for i in 1:length(weights)
        wp = weights[i]
        require((wp isa Vector) && length(wp) == 2, tag * ": malformed weight pair")
        mult = parse_strict_uint_str(wp[2], tag * ".weight", false)
        rvec = row_vecs[i]
        for (key, coeff) in rvec
            d_cnt = get(totals, key, nothing)
            if d_cnt === nothing
                d_cnt = Dict{BigInt,BigInt}()
                totals[key] = d_cnt
            end
            d = denominator(coeff)
            d_cnt[d] = get(d_cnt, d, BigInt(0)) + mult * numerator(coeff)
        end
    end

    all_keys = union(Set(keys(totals)), Set(keys(expected)))
    for key in all_keys
        accum = ZERO_R
        d_cnt = get(totals, key, nothing)
        if d_cnt !== nothing
            for (d, n) in d_cnt
                if n != 0
                    accum += (n // d)
                end
            end
        end
        target_val = denominator_v * get(expected, key, ZERO_R)
        require(accum == target_val, tag * ": exact coordinate mismatch at key=" * string(key))
    end
    return length(weights)
end

function format_decimal_trunc(r::Rat, digits::Int)::String
    neg = r < 0
    ar = neg ? -r : r
    scale = BigInt(10)^digits
    scaled = fld(BigInt(numerator(ar)) * scale, BigInt(denominator(ar)))
    ip, fp = divrem(scaled, scale)
    return (neg ? "-" : "") * string(ip) * "." * lpad(string(fp), digits, '0')
end

function rat_fmt(r::Rat)::String
    return string(numerator(r)) * "/" * string(denominator(r))
end

function check_reported_bounds(exact_ckl::Rat, rep, sota_main::Rat, sota_pr1100::Rat, sota_pr1062::Rat)
    rep_ckl = parse_rat(get_req(rep, "universal_kl", "reported"), "reported.universal_kl")
    rep_c18 = parse_rat(get_req(rep, "cover", "reported"), "reported.cover")
    require(rep_c18 == ONE_R + rep_ckl, "reported cover != 1 + universal_kl")
    exact_c18 = ONE_R + exact_ckl
    require(ZERO_R < exact_ckl && exact_ckl < (BigInt(4) // BigInt(1)), "exact_ckl not below 4")
    require(exact_ckl < rep_ckl, "exact_ckl not strictly below reported universal_kl")
    require(exact_c18 < rep_c18 && rep_c18 < sota_pr1062 && sota_pr1062 < sota_pr1100 && sota_pr1100 < sota_main,
            "bounds ordering failed")
    return (exact_c18, rep_ckl, rep_c18)
end

function verify_header(cert)
    require(cert isa Dict, "root must be JSON object")
    require(get_req(cert, "schema_version", "root") == "c18a_ub_cert_v1", "invalid schema_version")
    require(get_req(cert, "world_record_id", "root") == "WR_85", "invalid world_record_id")
    require(get_req(cert, "constant", "root") == "C_18a", "invalid constant")
    require(get_req(cert, "direction", "root") == "UB", "invalid direction")
    require(get_req(cert, "unconditional", "root") === false, "WR #85 C_18a UB must have unconditional == false")

    sota = get_req(cert, "sota_reference", "root")
    sota_sha = sha256_str(canonical_json_str(sota))
    require(sota_sha == PINNED_SOTA_SHA256, "sota_reference SHA-256 mismatch")

    bridge = get_req(cert, "upstream_bridge", "root")
    bridge_sha = sha256_str(canonical_json_str(bridge))
    require(bridge_sha == PINNED_BRIDGE_SHA256, "upstream_bridge SHA-256 mismatch")
    require(get_req(bridge, "upstream_license", "upstream_bridge") == "MIT", "upstream_bridge must be MIT")

    sota_main = parse_rat(get_req(sota, "live_main_sota_ub", "sota"), "sota.main")
    sota_pr1100 = parse_rat(get_req(sota, "live_pr1100_sota_ub", "sota"), "sota.pr1100")
    sota_pr1062 = parse_rat(get_req(sota, "live_pr1062_sota_ub", "sota"), "sota.pr1062")

    start_cap = parse_rat(get_req(cert, "elementary_start", "root"), "elementary_start")
    require(start_cap == ELEMENTARY_START, "elementary_start must equal 16/1")
    kl_trial = parse_rat(get_req(cert, "kl_trial", "root"), "kl_trial")
    require(kl_trial > ZERO_R, "kl_trial must be strictly positive")

    raw_curve = get_req(cert, "kl_curve", "root")
    require((raw_curve isa Vector) && !isempty(raw_curve), "kl_curve nonempty")
    kab = Vector{Tuple{Rat,Rat}}(undef, length(raw_curve))
    for i in 1:length(raw_curve)
        pair = raw_curve[i]
        require((pair isa Vector) && length(pair) == 2, "kl_curve pair len 2")
        aa = parse_rat(pair[1], "kl_curve.a")
        bb = parse_rat(pair[2], "kl_curve.b")
        require(aa > ZERO_R && bb > ZERO_R, "kl_curve positive")
        kab[i] = (aa, bb)
    end

    rep = get_req(cert, "reported", "root")
    rep_ckl = parse_rat(get_req(rep, "universal_kl", "reported"), "reported.universal_kl")
    rep_c18 = parse_rat(get_req(rep, "cover", "reported"), "reported.cover")
    require(rep_c18 == ONE_R + rep_ckl, "reported cover != 1 + universal_kl")
    require(rep_c18 < sota_pr1062 && sota_pr1062 < sota_pr1100 && sota_pr1100 < sota_main,
            "reported cover does not strictly beat main & open PRs")

    row_catalog = get_req(cert, "row_catalog", "root")
    require((row_catalog isa Vector) && !isempty(row_catalog), "row_catalog nonempty")
    identities = get_req(cert, "identities", "root")
    require((identities isa Vector) && length(identities) > length(kab), "identities count")

    return Dict{String,Any}(
        "sota_sha" => sota_sha, "bridge_sha" => bridge_sha,
        "sota_main" => sota_main, "sota_pr1100" => sota_pr1100, "sota_pr1062" => sota_pr1062,
        "start_cap" => start_cap, "kl_trial" => kl_trial, "kab" => kab,
        "rep_ckl" => rep_ckl, "rep_c18" => rep_c18,
        "row_catalog" => row_catalog, "identities" => identities,
    )
end

function verify_cert_obj(cert, header_only::Bool = false)
    check_elementary_identities()
    hdr = verify_header(cert)
    if header_only
        return hdr
    end

    kab = hdr["kab"]::Vector{Tuple{Rat,Rat}}
    kl_trial = hdr["kl_trial"]::Rat
    row_catalog = hdr["row_catalog"]::Vector{Any}
    n_cat = length(row_catalog)
    identities = hdr["identities"]::Vector{Any}

    m_inner = Diagram("inner")
    inner_cache = Dict{Int,LinVec}()

    m_kl = Diagram("kl")
    kl_norm = d_primary(m_kl)
    kl_inv_cache = Dict{Int,LinVec}()
    kl_cyc_cache = Dict{Tuple{Int,Rat},LinVec}()

    results = Dict{String,Rat}()
    expected_klbranches = Set{String}("klbranch" * string(j) for j in 0:(length(kab) - 1))
    seen_klstep = false
    prior_kl_bound = hdr["start_cap"]::Rat
    total_multipliers = 0

    for entry in identities
        require(entry isa Dict, "identity must be object")
        tag = get_req(entry, "id", "identity")
        mode = get_req(entry, "mode", string(tag))
        require((tag isa String) && !haskey(results, tag), "Duplicate or invalid id")
        bound = parse_rat(get_req(entry, "bound", tag), tag * ".bound")
        require(bound > ZERO_R, tag * ": bound must be strictly positive")

        if startswith(tag, "klbranch")
            require(!seen_klstep, tag * ": klbranch after klstep (DAG violation)")
            require(mode == "inner", tag * ": klbranch must have mode=inner")
            idx = parse_bounded_int(get_req(entry, "target", tag), 0, length(kab) - 1, tag * ".target")
            require(tag == "klbranch" * string(idx), tag * ": id/target mismatch")
            require(bound < ONE_R, tag * ": klbranch contraction failed")
            weights = get_req(entry, "weights", tag)
            require((weights isa Vector) && !isempty(weights), tag * ": weights nonempty")
            rvecs = Vector{LinVec}(undef, length(weights))
            for wi in 1:length(weights)
                wp = weights[wi]
                require((wp isa Vector) && length(wp) == 2, tag * ": weight pair")
                rid = parse_bounded_int(wp[1], 0, n_cat - 1, tag * ".row_id")
                rv = get(inner_cache, rid, nothing)
                if rv === nothing
                    rv = d_row(m_inner, row_catalog[rid + 1], kl_trial, kab, true)
                    inner_cache[rid] = rv
                end
                rvecs[wi] = rv
            end
            norm = lin(Tuple{Rat,LinVec}[(kab[idx + 1][1], XX), (kab[idx + 1][2], SS)])
            expected = lin(Tuple{Rat,LinVec}[(bound, norm), (-ONE_R, GOAL)])
            total_multipliers += verify_identity_rows(entry, rvecs, expected)
            results[tag] = bound
        elseif startswith(tag, "klstep")
            require(issubset(expected_klbranches, keys(results)), tag * ": klstep before all klbranches verified")
            seen_klstep = true
            require(mode == "kl", tag * ": klstep must have mode=kl")
            require(get_req(entry, "use_klcurve", tag) === true, tag * ": use_klcurve must be true")
            kl_cap = parse_rat(get_req(entry, "kl_cap", tag), tag * ".kl_cap")
            require(kl_cap >= prior_kl_bound, tag * ": circular kl_cap < prior_bound")
            require(bound < kl_cap, tag * ": non-descending klstep bound >= kl_cap")
            scale = kl_cap > kl_trial ? (kl_cap / kl_trial) : ONE_R
            sc_curve = scale == ONE_R ? kab : Tuple{Rat,Rat}[(scale * a, scale * b) for (a, b) in kab]
            m_kl.kl_cap = kl_cap
            weights = get_req(entry, "weights", tag)
            require((weights isa Vector) && !isempty(weights), tag * ": weights nonempty")
            rvecs = Vector{LinVec}(undef, length(weights))
            for wi in 1:length(weights)
                wp = weights[wi]
                require((wp isa Vector) && length(wp) == 2, tag * ": weight pair")
                rid = parse_bounded_int(wp[1], 0, n_cat - 1, tag * ".row_id")
                rspec = row_catalog[rid + 1]
                require((rspec isa Vector) && length(rspec) >= 1 && (rspec[1] isa String), tag * ": row_spec")
                rtag = rspec[1]::String
                local rv::LinVec
                if rtag == "cyc"
                    ck = (rid, scale)
                    cv = get(kl_cyc_cache, ck, nothing)
                    if cv === nothing
                        rv = d_row(m_kl, rspec, ZERO_R, sc_curve, true)
                        kl_cyc_cache[ck] = rv
                    else
                        rv = cv
                    end
                elseif startswith(rtag, "klself_")
                    rv = d_row(m_kl, rspec, ZERO_R, sc_curve, true)
                else
                    iv = get(kl_inv_cache, rid, nothing)
                    if iv === nothing
                        rv = d_row(m_kl, rspec, ZERO_R, sc_curve, true)
                        kl_inv_cache[rid] = rv
                    else
                        rv = iv
                    end
                end
                rvecs[wi] = rv
            end
            expected = lin(Tuple{Rat,LinVec}[(bound, kl_norm), (-ONE_R, GOAL)])
            total_multipliers += verify_identity_rows(entry, rvecs, expected)
            results[tag] = bound
            prior_kl_bound = bound
        else
            fail("Unknown identity id: " * tag)
        end
    end

    require(issubset(expected_klbranches, keys(results)), "Missing klbranch identities")
    klstep_vals = Rat[v for (k, v) in results if startswith(k, "klstep")]
    require(!isempty(klstep_vals), "No klstep identities present")

    kl_ratio = maximum(Rat[results["klbranch" * string(j)] for j in 0:(length(kab) - 1)])
    require(kl_ratio < ONE_R, "KL cyclic bootstrap did not strictly contract")

    exact_ckl = minimum(klstep_vals)
    exact_c18, rep_ckl, rep_c18 = check_reported_bounds(
        exact_ckl, get_req(cert, "reported", "root"),
        hdr["sota_main"], hdr["sota_pr1100"], hdr["sota_pr1062"]
    )

    return Dict{String,Any}(
        "sota_sha" => hdr["sota_sha"], "bridge_sha" => hdr["bridge_sha"],
        "n_klbranches" => length(kab), "n_klsteps" => length(klstep_vals),
        "n_rows" => n_cat, "total_multipliers" => total_multipliers,
        "kl_ratio" => kl_ratio, "exact_ckl" => exact_ckl, "exact_c18" => exact_c18,
        "rep_ckl" => rep_ckl, "rep_c18" => rep_c18,
        "sota_main" => hdr["sota_main"], "sota_pr1100" => hdr["sota_pr1100"], "sota_pr1062" => hdr["sota_pr1062"],
        "gain_main" => hdr["sota_main"] - rep_c18,
        "gain_pr1100" => hdr["sota_pr1100"] - rep_c18,
        "gain_pr1062" => hdr["sota_pr1062"] - rep_c18,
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
    expect_reject("NC-01_float_literal", () -> strict_json_loads_str("{\"x\": 4.98587705}"))
    expect_reject("NC-02_sci_notation", () -> strict_json_loads_str("{\"x\": 4.98e0}"))
    expect_reject("NC-03_nan_token", () -> strict_json_loads_str("{\"x\": NaN}"))
    expect_reject("NC-04_nested_dup_key", () -> strict_json_loads_str("{\"a\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC-05_invalid_unicode", () -> strict_json_loads_str("{\"s\": \"\\uZZZZ\"}"))
    expect_reject("NC-06_lone_surrogate", () -> strict_json_loads_str("{\"s\": \"\\uD800\"}"))
    expect_reject("NC-07_non_ascii_digit", () -> parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", () -> parse_rat("\u00b2/3", "nc08"))

    # Shallow copies only (avoid duplicating 170 MB identities!)
    c = copy(base_cert); c["unconditional"] = true
    expect_reject("NC-09_forged_unconditional_true", () -> verify_cert_obj(c, true))

    c = copy(base_cert); c["sota_reference"] = copy(base_cert["sota_reference"]); c["sota_reference"]["live_pr1062_sota_ub"] = "5/1"
    expect_reject("NC-10_forged_sota_pin", () -> verify_cert_obj(c, true))

    c = copy(base_cert); c["upstream_bridge"] = copy(base_cert["upstream_bridge"]); c["upstream_bridge"]["upstream_license"] = "Apache-2.0"
    expect_reject("NC-11_forged_upstream_bridge", () -> verify_cert_obj(c, true))

    c = copy(base_cert); c["elementary_start"] = "15/1"
    expect_reject("NC-12_forged_elementary_start", () -> verify_cert_obj(c, true))

    kab = Tuple{Rat,Rat}[(parse_rat(p[1], "a"), parse_rat(p[2], "b")) for p in base_cert["kl_curve"]]
    kl_trial = parse_rat(base_cert["kl_trial"], "kl_trial")
    row_cat = base_cert["row_catalog"]
    ids = base_cert["identities"]
    br0 = ids[findfirst(e -> e["id"] == "klbranch0", ids)]
    st0 = ids[findfirst(e -> e["id"] == "klstep0", ids)]
    st1 = ids[findfirst(e -> e["id"] == "klstep1", ids)]

    function check_single_klstep(entry; prior_cap::Rat = ELEMENTARY_START, unscaled::Bool = false)
        kl_cap = parse_rat(entry["kl_cap"], "kl_cap")
        bound = parse_rat(entry["bound"], "bound")
        require(kl_cap >= prior_cap, "circular kl_cap")
        require(bound < kl_cap, "non-descending klstep")
        scale = unscaled ? ONE_R : (kl_cap > kl_trial ? (kl_cap / kl_trial) : ONE_R)
        sc_curve = Tuple{Rat,Rat}[(scale * a, scale * b) for (a, b) in kab]
        m = Diagram("kl")
        m.kl_cap = kl_cap
        rvecs = LinVec[]
        for wp in entry["weights"]
            rspec = (wp[1] isa Integer) ? row_cat[Int(wp[1]) + 1] : wp[1]
            push!(rvecs, d_row(m, rspec, ZERO_R, sc_curve, true))
        end
        verify_identity_rows(entry, rvecs, lin(Tuple{Rat,LinVec}[(bound, d_primary(m)), (-ONE_R, GOAL)]))
    end

    function check_single_klbranch(entry)
        idx = Int(entry["target"])
        bound = parse_rat(entry["bound"], "bound")
        require(bound < ONE_R, "non-contracting klbranch")
        m = Diagram("inner")
        rvecs = LinVec[d_row(m, row_cat[Int(wp[1]) + 1], kl_trial, kab, true) for wp in entry["weights"]]
        norm = lin(Tuple{Rat,LinVec}[(kab[idx + 1][1], XX), (kab[idx + 1][2], SS)])
        verify_identity_rows(entry, rvecs, lin(Tuple{Rat,LinVec}[(bound, norm), (-ONE_R, GOAL)]))
    end

    e = deepcopy(st0); e["weights"][1][2] = string(parse(BigInt, e["weights"][1][2]) + BigInt(1))
    expect_reject("NC-13_perturb_multiplier_plus1", () -> check_single_klstep(e))

    e = deepcopy(st0); e["weights"][1][2] = "0"
    expect_reject("NC-14_zero_multiplier", () -> check_single_klstep(e))

    e = deepcopy(st0); push!(e["weights"], Any[Any["klplus", Any[Any[], 1]], "1"])
    expect_reject("NC-15_inject_klplus_uniform_leak", () -> check_single_klstep(e))

    e = deepcopy(st0); push!(e["weights"], Any[Any["general", Any[Any[], 1], Any[Any[], 2]], "1"])
    expect_reject("NC-16_inject_general_row", () -> check_single_klstep(e))

    e = deepcopy(st0); push!(e["weights"], Any[Any["klself_match", Any[Any[], 1], Any[Any[], 1]], "1"])
    expect_reject("NC-17_trivial_match_tautology", () -> check_single_klstep(e))

    e = deepcopy(st1)
    b0 = parse_rat(st0["bound"], "b0")
    e["kl_cap"] = rat_fmt(b0 - (BigInt(1) // BigInt(1000)))
    expect_reject("NC-18_circular_kl_cap", () -> check_single_klstep(e; prior_cap=b0))

    e = deepcopy(br0); e["bound"] = "1/1"
    expect_reject("NC-19_non_contracting_klbranch", () -> check_single_klbranch(e))

    e = deepcopy(st0)
    expect_reject("NC-20_unscaled_kl_curve", () -> check_single_klstep(e; unscaled=true))

    c = copy(base_cert); bad_ids = Any[st0, br0]; for _ in 1:length(kab); push!(bad_ids, br0); end
    c["identities"] = bad_ids
    expect_reject("NC-21_dag_klstep_before_klbranch", () -> verify_cert_obj(c, false))

    low_ckl = res["exact_ckl"] - (BigInt(1) // BigInt(10)^9)
    low_c18 = ONE_R + low_ckl
    bad_rep = Dict{String,Any}("universal_kl" => rat_fmt(low_ckl), "cover" => rat_fmt(low_c18))
    expect_reject("NC-22_dishonest_downward_rounding", () -> check_reported_bounds(
        res["exact_ckl"], bad_rep, res["sota_main"], res["sota_pr1100"], res["sota_pr1062"]
    ))

    return 22
end

function main()::Int
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c18a_ub_cert.json")
    try
        sha256_self_test()
        cert_sha = sha256_file(cert_path)
        raw_bytes = read(cert_path)
        cert = strict_json_loads(raw_bytes)
        raw_bytes = UInt8[]
        GC.gc()
        res = verify_cert_obj(cert, false)
        nc_passed = run_negative_controls(cert, res)

        println("C_18a UB INDEPENDENT VERIFICATION")
        println("CERT_SHA256: ", cert_sha)
        println("SOTA_PIN_SHA256: ", res["sota_sha"])
        println("BRIDGE_PIN_SHA256: ", res["bridge_sha"])
        println("UNCONDITIONAL: false")
        println("IDENTITIES: ", res["n_klbranches"] + res["n_klsteps"],
                " (", res["n_klbranches"], " klbranch + ", res["n_klsteps"],
                " klstep, catalog=", res["n_rows"], ", mults=", res["total_multipliers"], ")")
        println("KL_BRANCH_MAX_RATIO_DEC12: ", format_decimal_trunc(res["kl_ratio"], 12))
        println("EXACT_CKL_DEC12: ", format_decimal_trunc(res["exact_ckl"], 12))
        println("EXACT_C18_DEC12: ", format_decimal_trunc(res["exact_c18"], 12))
        println("CLAIMED_CKL: ", rat_fmt(res["rep_ckl"]))
        println("CLAIMED_UB: ", rat_fmt(res["rep_c18"]))
        println("CLAIMED_UB_DEC12: ", format_decimal_trunc(res["rep_c18"], 12))
        println("SOTA_MAIN_UB: ", rat_fmt(res["sota_main"]))
        println("SOTA_PR1100_UB: ", rat_fmt(res["sota_pr1100"]))
        println("SOTA_PR1062_UB: ", rat_fmt(res["sota_pr1062"]))
        println("GAIN_VS_MAIN: ", rat_fmt(res["gain_main"]))
        println("GAIN_VS_PR1100: ", rat_fmt(res["gain_pr1100"]))
        println("GAIN_VS_PR1062: ", rat_fmt(res["gain_pr1062"]))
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
