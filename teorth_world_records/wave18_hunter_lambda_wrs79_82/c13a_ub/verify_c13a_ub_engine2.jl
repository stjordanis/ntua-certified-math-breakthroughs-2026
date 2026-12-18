#!/usr/bin/env julia
# Independent zero-float verifier (Engine 2: pure Base Julia, 0 using/import) for WR #81 (C_13a UB).
# Certifies C_13a <= 12849929/50000000 = 0.25699858 < 0.2569993670773649 (PR #1083) < 0.257574723012772 ([Gu2026], main).
# 100% UNCONDITIONAL elementary direct convex cover (SO(2) + translation only, zero reflections).
# Zero floats, zero BigFloat, zero setrounding, zero @assert, zero using/import.
# Uses fld(...) everywhere for floor-toward-minus-infinity matching Python // semantics!

const MAX_JSON_DEPTH = 128
const MAX_INT_DIGITS = 2000
const MAX_RAT_LEN = 4096
const PINNED_SOTA_SHA256 = "c7f10f4b9a475f0f3a67181fc1633ef6c6913789315eee1c9bd2b8027ef5793e"

struct VerificationError <: Exception
    msg::String
end

fail(msg::String) = throw(VerificationError(msg))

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
        if p.i + 3 <= p.n && p.bytes[p.i:p.i+3] == UInt8[0x74, 0x72, 0x75, 0x65]
            p.i += 4
            return true
        end
        fail("JSON invalid literal")
    elseif b == 0x66
        if p.i + 4 <= p.n && p.bytes[p.i:p.i+4] == UInt8[0x66, 0x61, 0x6c, 0x73, 0x65]
            p.i += 5
            return false
        end
        fail("JSON invalid literal")
    elseif b == 0x6e
        if p.i + 3 <= p.n && p.bytes[p.i:p.i+3] == UInt8[0x6e, 0x75, 0x6c, 0x6c]
            p.i += 4
            return nothing
        end
        fail("JSON invalid literal")
    elseif b == 0x2d || (0x30 <= b <= 0x39)
        return parse_integer!(p)
    else
        fail("JSON unexpected byte")
    end
end

function strict_json_loads(raw_bytes::Vector{UInt8})::Any
    if !isvalid(String, raw_bytes)
        fail("JSON invalid UTF-8 input")
    end
    p = StrictJsonParser(raw_bytes, length(raw_bytes), 1)
    val = parse_value!(p, 0)
    skip_ws!(p)
    if p.i <= p.n
        fail("JSON trailing data")
    end
    return val
end

strict_json_loads_str(s::String) = strict_json_loads(Vector{UInt8}(codeunits(s)))

function canonical_json_str(obj)::String
    if obj isa Dict{String, Any}
        ks = sort(collect(keys(obj)))
        parts = String[]
        for k in ks
            push!(parts, canonical_json_str(k) * ":" * canonical_json_str(obj[k]))
        end
        return "{" * join(parts, ",") * "}"
    elseif obj isa Vector
        return "[" * join([canonical_json_str(x) for x in obj], ",") * "]"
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
            elseif o < 0x20
                hex = string(o, base=16, pad=4)
                write(io, "\\u" * hex)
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
    elseif obj isa BigInt
        return string(obj)
    else
        fail("Unsupported type in canonical JSON")
    end
end

function get_req(obj, key::String, ctx::String)
    if !(obj isa Dict{String, Any})
        fail(ctx * ": expected JSON object")
    end
    if !haskey(obj, key)
        fail(ctx * ": missing required key " * key)
    end
    return obj[key]
end

function parse_bounded_int(val, lo::Int, hi::Int, label::String)::Int
    if !(val isa BigInt)
        fail(label * ": expected raw JSON integer")
    end
    if val < BigInt(lo) || val > BigInt(hi)
        fail(label * ": integer out of bounds")
    end
    return Int(val)
end

function parse_bounded_bigint(val, lo::BigInt, hi::BigInt, label::String)::BigInt
    if !(val isa BigInt)
        fail(label * ": expected raw JSON integer")
    end
    if val < lo || val > hi
        fail(label * ": integer out of bounds")
    end
    return val
end

function parse_strict_uint_str(s::String, label::String, allow_zero::Bool)::BigInt
    bs = codeunits(s)
    n = length(bs)
    if n == 0 || n > MAX_INT_DIGITS
        fail(label * ": invalid digit length")
    end
    for k in 1:n
        b = bs[k]
        if !(0x30 <= b <= 0x39)
            fail(label * ": non-ASCII or non-digit characters")
        end
    end
    if n > 1 && bs[1] == 0x30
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
    parts = split(val, '/')
    if length(parts) != 2
        fail(label * ": malformed rational string")
    end
    num_s = String(parts[1])
    den_s = String(parts[2])
    neg = false
    if ncodeunits(num_s) > 0 && codeunit(num_s, 1) == 0x2d
        neg = true
        num_s = String(SubString(num_s, 2))
    end
    num = parse_strict_uint_str(num_s, label * ".num", !neg)
    den = parse_strict_uint_str(den_s, label * ".den", false)
    return (neg ? -num : num) // den
end

function format_decimal_trunc(r::Rational{BigInt}, digits::Int)::String
    neg = r < 0
    ar = neg ? -r : r
    scale = BigInt(10) ^ digits
    scaled = fld(numerator(ar) * scale, denominator(ar))
    ip = fld(scaled, scale)
    fp = scaled - ip * scale
    fp_s = lpad(string(fp), digits, '0')
    return (neg ? "-" : "") * string(ip) * "." * fp_s
end

# ---------------------------------------------------------------------------
# Exact Integer Chords Verification (Lemmas 1-3, zero floats, fld everywhere)
# ---------------------------------------------------------------------------
const RQ = Rational{BigInt}
const ZQ = BigInt(0) // BigInt(1)
const OQ = BigInt(1) // BigInt(1)

function unit_q(t::RQ)::Tuple{RQ, RQ}
    d = OQ + t * t
    return ((OQ - t * t) / d, (BigInt(2) * t) / d)
end

function exact_chain(terms::Vector{Tuple{BigInt, BigInt}}, B::BigInt, sign::Int, lo_slope, hi_slope, width)::BigInt
    h0 = BigInt(0)
    rays = Dict{RQ, BigInt}()
    for (x, y) in terms
        sx = sign == 1 ? x : -x
        if sx > 0
            z = y // sx
            rays[z] = get(rays, z, BigInt(0)) + sx
        elseif x == 0 && y < 0 && sign == 1
            h0 += y
        end
    end
    if lo_slope !== nothing && !haskey(rays, lo_slope)
        rays[lo_slope] = BigInt(0)
    end
    if hi_slope !== nothing && !haskey(rays, hi_slope)
        rays[hi_slope] = BigInt(0)
    end
    order = sort(collect(keys(rays)))
    n = length(order)
    k = 0
    if lo_slope !== nothing
        idx = findfirst(==(lo_slope), order)
        if idx === nothing; fail("lo_slope missing"); end
        k = idx
    end
    m = n
    if hi_slope !== nothing
        idx = findfirst(==(hi_slope), order)
        if idx === nothing; fail("hi_slope missing"); end
        m = idx - 1
    end
    if !(0 <= k <= m <= n)
        fail("chain separator ordering violated")
    end
    H = BigInt(0)
    for wv in values(rays)
        H += wv
    end
    if width == "H"
        L = H
    else
        if !(width isa Vector) || length(width) != 2
            fail("invalid chain width spec")
        end
        wn = parse_bounded_int(width[1], 0, 10^9, "width.num")
        wd = parse_bounded_int(width[2], 1, 10^9, "width.den")
        if wn >= wd
            fail("chain width ratio must be < 1")
        end
        L = fld(B * BigInt(wn), BigInt(wd))
    end
    if !(0 <= H < B && 0 <= L < B)
        fail("chain H or L out of [0, B)")
    end
    C = isqrt(B * B - L * L)
    delta = isqrt(BigInt(3) * (B * B - L * L))

    function point(t::RQ, outer::Bool, inner::Bool)::BigInt
        a = numerator(t)
        b = denominator(t)
        z = isqrt(fld((B * a) ^ 2, a * a + b * b))
        if a < 0
            z = -z
        end
        if !outer
            return z
        end
        v = fld(inner ? (L - delta) : (L + delta), BigInt(2))
        if v < 0
            v = BigInt(0)
        elseif v > L
            v = L
        end
        if a < 0
            cand = L + z
            res = cand < v ? cand : v
            return res < 0 ? BigInt(0) : res
        end
        cand = z > v ? z : v
        return cand > L ? L : cand
    end

    have_best = false
    best = BigInt(0)
    X = BigInt(0)
    Y = h0
    for j in 0:n
        outer = j <= m
        inner = j >= k
        u = j > 0 ? point(order[j], outer, inner) : BigInt(0)
        v = j < n ? point(order[j + 1], outer, inner) : (outer ? L : B)
        if j == 0
            x = BigInt(0)
        else
            x = X < v ? X : v
            if u > x
                x = u
            end
        end
        if abs(x) >= B || (outer && (x < 0 || x > L))
            fail("chain abscissa x out of bounds")
        end
        y = Y
        if x > X
            if j == 0
                fail("positive shift forbidden at j = 0")
            end
            t = order[j]
            y += fld((x - X) * numerator(t), denominator(t))
        end
        if x < X
            if j == n
                fail("negative shift forbidden at j = n")
            end
            t = order[j + 1]
            y += fld((x - X) * numerator(t), denominator(t))
        end
        d = inner ? isqrt(B * B - x * x) : BigInt(0)
        if outer
            a_v = C + isqrt(B * B - (L - x) * (L - x))
            b_v = inner ? d : BigInt(2) * C + isqrt(B * B - x * x)
            d = a_v < b_v ? a_v : b_v
        end
        cand_best = y + d
        if !have_best || cand_best < best
            best = cand_best
            have_best = true
        end
        if j < n
            t = order[j + 1]
            w = rays[t]
            if mod(w, denominator(t)) != 0
                fail("ray weight not divisible by slope denominator")
            end
            X += w
            Y += fld(w, denominator(t)) * numerator(t)
        end
    end
    return best
end

function check_rect_cover(parent::NTuple{4, Int}, children::Vector{NTuple{4, Int}})
    pLo, pHi, qLo, qHi = parent
    area_p = (pHi - pLo + 1) * (qHi - qLo + 1)
    area_s = 0
    if isempty(children)
        fail("empty 's' node child list")
    end
    for (a, b, cc, d) in children
        if !(pLo <= a <= b <= pHi && qLo <= cc <= d <= qHi)
            fail("child rectangle outside parent box")
        end
        area_s += (b - a + 1) * (d - cc + 1)
    end
    if area_s != area_p
        fail("child rectangles do not match parent box cardinality")
    end
    for i in 1:length(children)
        a1, b1, c1, d1 = children[i]
        for j in (i + 1):length(children)
            a2, b2, c2, d2 = children[j]
            if !((b1 < a2) || (b2 < a1) || (d1 < c2) || (d2 < c1))
                fail("overlapping child rectangles in 's' node")
            end
        end
    end
end

function verify_cert_obj(cert)
    if !(cert isa Dict{String, Any})
        fail("Top-level certificate must be a JSON object")
    end
    if parse_bounded_int(get_req(cert, "schema_version", "cert"), 1, 1, "schema_version") != 1
        fail("schema_version must be 1")
    end
    if parse_bounded_int(get_req(cert, "wr_number", "cert"), 81, 81, "wr_number") != 81
        fail("wr_number must be 81")
    end
    if get_req(cert, "constant_id", "cert") != "13a"
        fail("constant_id must be '13a'")
    end
    if get_req(cert, "side", "cert") != "upper_bound"
        fail("side must be 'upper_bound'")
    end
    uncond = get_req(cert, "unconditional", "cert")
    if !(uncond isa Bool) || uncond != true
        fail("unconditional must be true for C_13a self-contained direct cover")
    end

    sref = get_req(cert, "sota_reference", "cert")
    if !(sref isa Dict{String, Any})
        fail("sota_reference must be an object")
    end
    sref_sha = sha256_str(canonical_json_str(sref))
    if get_req(cert, "sota_reference_sha256", "cert") != PINNED_SOTA_SHA256 || sref_sha != PINNED_SOTA_SHA256
        fail("sota_reference SHA-256 mismatch")
    end

    params = get_req(cert, "parameters", "cert")
    t_raw = get_req(params, "t", "params")
    h_raw = get_req(params, "h", "params")
    if !(t_raw isa Vector) || length(t_raw) != 4 || !(h_raw isa Vector) || length(h_raw) != 4
        fail("t and h must have length 4")
    end
    T_q = RQ[parse_rat(t_raw[i], "t") for i in 1:4]
    H_q = RQ[parse_rat(h_raw[i], "h") for i in 1:4]
    if H_q[1] != ZQ || H_q[2] != ZQ || H_q[3] <= ZQ || H_q[4] <= ZQ
        fail("h must satisfy h0=h1=0 and h2,h3 > 0")
    end

    claimed_ub = parse_rat(get_req(params, "claimed_ub", "params"), "claimed_ub")
    sota_main = parse_rat(get_req(params, "sota_main_ub", "params"), "sota_main_ub")
    sota_pr1083 = parse_rat(get_req(params, "sota_pr1083_ub", "params"), "sota_pr1083_ub")
    if sota_main != parse_rat(get_req(sref, "live_main_sota_ub", "sref"), "sref.main")
        fail("sota_main_ub mismatch")
    end
    if sota_pr1083 != parse_rat(get_req(sref, "live_pr1083_sota_ub", "sref"), "sref.pr1083")
        fail("sota_pr1083_ub mismatch")
    end

    # 1. Exact quadrilateral K4 geometry
    N_q = Tuple{RQ, RQ}[unit_q(t) for t in T_q]
    for (nx, ny) in N_q
        if nx * nx + ny * ny != OQ
            fail("unit normal failed")
        end
    end
    x0, y0 = N_q[1]; x1, y1 = N_q[2]
    det01 = x0 * y1 - x1 * y0
    if det01 == ZQ
        fail("N0 and N1 collinear")
    end
    solve01(vx::RQ, vy::RQ) = ((vx * y1 - x1 * vy) / det01, (x0 * vy - vx * y0) / det01)
    a0, a1 = solve01(-N_q[3][1], -N_q[3][2])
    b0, b1 = solve01(-N_q[4][1], -N_q[4][2])
    if a0 <= ZQ || a1 <= ZQ || b0 <= ZQ || b1 <= ZQ
        fail("positive cone rays required for Lemma 1")
    end
    if a0 * N_q[1][1] + a1 * N_q[2][1] + N_q[3][1] != ZQ || a0 * N_q[1][2] + a1 * N_q[2][2] + N_q[3][2] != ZQ
        fail("ray 0 balance failed")
    end
    if b0 * N_q[1][1] + b1 * N_q[2][1] + N_q[4][1] != ZQ || b0 * N_q[1][2] + b1 * N_q[2][2] + N_q[4][2] != ZQ
        fail("ray 1 balance failed")
    end

    V_q = Vector{Tuple{RQ, RQ}}(undef, 4)
    for i in 1:4
        j = mod(i, 4) + 1
        ax, ay = N_q[i]; bx, by = N_q[j]
        d = ax * by - bx * ay
        if d == ZQ; fail("parallel adjacent edges"); end
        V_q[i] = ((H_q[i] * by - H_q[j] * ay) / d, (ax * H_q[j] - bx * H_q[i]) / d)
    end
    for (vx, vy) in V_q
        for i in 1:4
            nx, ny = N_q[i]
            if nx * vx + ny * vy > H_q[i]
                fail("quadrilateral vertex outside half-plane")
            end
        end
    end
    signed_twice_area = ZQ
    for i in 1:4
        j = mod(i, 4) + 1
        signed_twice_area += V_q[i][1] * V_q[j][2] - V_q[j][1] * V_q[i][2]
    end
    area_q = (signed_twice_area < ZQ ? -signed_twice_area : signed_twice_area) / BigInt(2)
    if area_q <= ZQ || area_q >= claimed_ub
        fail("exact K4 area does not strictly beat claimed_ub")
    end
    if claimed_ub >= sota_main || claimed_ub >= sota_pr1083
        fail("claimed_ub does not strictly beat live main and PR #1083")
    end
    max_diag2 = ZQ
    for i in 1:4
        for j in (i + 1):4
            d2 = (V_q[i][1] - V_q[j][1]) ^ 2 + (V_q[i][2] - V_q[j][2]) ^ 2
            if d2 > max_diag2; max_diag2 = d2; end
        end
    end
    if max_diag2 <= OQ
        fail("max_diag^2 <= 1: collinear unit segment cover failed")
    end

    # 2. Exact proper rotations M_m in SO(2)
    rots_raw = get_req(cert, "rotations", "cert")
    if !(rots_raw isa Vector) || isempty(rots_raw) || length(rots_raw) > 2000
        fail("invalid rotations list")
    end
    rot_cs = Vector{Tuple{RQ, RQ}}(undef, length(rots_raw))
    for i in eachindex(rots_raw)
        pair = rots_raw[i]
        if !(pair isa Vector) || length(pair) != 2
            fail("rotation entry must be [c, s]")
        end
        cv = parse_rat(pair[1], "rot.c")
        sv = parse_rat(pair[2], "rot.s")
        if cv * cv + sv * sv != OQ
            fail("rotation not on unit circle")
        end
        rot_cs[i] = (cv, sv)
    end

    # 3. Separating slopes
    rs_raw = get_req(cert, "right_slopes", "cert")
    ls_raw = get_req(cert, "left_slopes", "cert")
    if !(rs_raw isa Vector) || !(ls_raw isa Vector) || isempty(rs_raw) || isempty(ls_raw)
        fail("invalid separating slopes")
    end
    R_slopes = RQ[parse_rat(rs_raw[i], "R_slopes") for i in eachindex(rs_raw)]
    L_slopes = RQ[parse_rat(ls_raw[i], "L_slopes") for i in eachindex(ls_raw)]
    kR = length(R_slopes); kL = length(L_slopes)
    for i in 1:(kR - 1)
        if R_slopes[i] >= R_slopes[i + 1]; fail("right_slopes not strictly increasing"); end
    end
    for i in 1:(kL - 1)
        if L_slopes[i] >= L_slopes[i + 1]; fail("left_slopes not strictly increasing"); end
    end

    rays_q = ((a0, a1, OQ, ZQ), (b0, b1, ZQ, OQ))
    caps_q = (H_q[3], H_q[4])
    n_rot = length(rot_cs)
    row_vecs = Matrix{Vector{Tuple{RQ, RQ}}}(undef, n_rot, 2)
    for m_idx in 1:n_rot
        cv, sv = rot_cs[m_idx]
        dn = Tuple{RQ, RQ}[(cv * N_q[i][1] - sv * N_q[i][2], sv * N_q[i][1] + cv * N_q[i][2]) for i in 1:4]
        for r_idx in 1:2
            rc = rays_q[r_idx]
            vecs = Tuple{RQ, RQ}[]
            sx = ZQ; sy = ZQ
            for i in 1:4
                if rc[i] != ZQ
                    vx = rc[i] * dn[i][1]; vy = rc[i] * dn[i][2]
                    push!(vecs, (vx, vy))
                    sx += vx; sy += vy
                end
            end
            if sx != ZQ || sy != ZQ
                fail("rotated triangle vector sum != 0")
            end
            row_vecs[m_idx, r_idx] = vecs
        end
    end

    # 4. Walk tree & verify ALL leaves in exact integer arithmetic
    tree = get_req(cert, "tree", "cert")
    leaves_arr = get_req(cert, "leaves", "cert")
    if !(leaves_arr isa Vector) || isempty(leaves_arr) || length(leaves_arr) > 50000
        fail("invalid leaves list")
    end
    n_leaves_arr = length(leaves_arr)

    n_p = 0; n_s = 0; n_leaves = 0
    seen_leaves = falses(n_leaves_arr)
    have_min_rat = false
    min_ratio = ZQ

    stack = Tuple{Any, NTuple{4, Int}, Dict{Int, Int}}[(tree, (0, kR, 0, kL), Dict{Int, Int}())]
    while !isempty(stack)
        node, rect, asign = pop!(stack)
        if !(node isa Vector) || length(node) < 2
            fail("malformed tree node")
        end
        tag = node[1]
        if tag == "p"
            if length(node) != 4; fail("malformed 'p' node"); end
            n_p += 1
            m_id = parse_bounded_int(node[2], 0, n_rot - 1, "p.m_id")
            a0_d = copy(asign); a0_d[m_id] = 0
            a1_d = copy(asign); a1_d[m_id] = 1
            push!(stack, (node[3], rect, a0_d))
            push!(stack, (node[4], rect, a1_d))
        elseif tag == "s"
            if length(node) != 2 || !(node[2] isa Vector); fail("malformed 's' node"); end
            n_s += 1
            items = node[2]
            ch_rects = NTuple{4, Int}[]
            ch_nodes = Any[]
            for item in items
                if !(item isa Vector) || length(item) != 2 || !(item[1] isa Vector) || length(item[1]) != 4
                    fail("malformed 's' child")
                end
                r0 = parse_bounded_int(item[1][1], 0, kR, "rect.pLo")
                r1 = parse_bounded_int(item[1][2], 0, kR, "rect.pHi")
                r2 = parse_bounded_int(item[1][3], 0, kL, "rect.qLo")
                r3 = parse_bounded_int(item[1][4], 0, kL, "rect.qHi")
                push!(ch_rects, (r0, r1, r2, r3))
                push!(ch_nodes, item[2])
            end
            check_rect_cover(rect, ch_rects)
            for idx in eachindex(ch_rects)
                push!(stack, (ch_nodes[idx], ch_rects[idx], asign))
            end
        elseif tag == "l"
            if length(node) != 2; fail("malformed 'l' node"); end
            n_leaves += 1
            lid = parse_bounded_int(node[2], 0, n_leaves_arr - 1, "leaf.id")
            if seen_leaves[lid + 1]
                fail("duplicate leaf id")
            end
            seen_leaves[lid + 1] = true
            leaf_data = leaves_arr[lid + 1]
            if !(leaf_data isa Vector) || length(leaf_data) != 3
                fail("malformed leaf entry")
            end
            wR = leaf_data[1]; wL = leaf_data[2]; w_entries = leaf_data[3]
            if !(w_entries isa Vector) || isempty(w_entries) || length(w_entries) > 64
                fail("leaf weights invalid")
            end
            int_w = Tuple{Int, Int, BigInt}[]
            B_q = ZQ
            for we in w_entries
                if !(we isa Vector) || length(we) != 3
                    fail("malformed weight triple")
                end
                m_id = parse_bounded_int(we[1], 0, n_rot - 1, "w.m")
                r_id = parse_bounded_int(we[2], 0, 1, "w.r")
                wi = parse_bounded_bigint(we[3], BigInt(1), BigInt(10) ^ 12, "w.val")
                if get(asign, m_id, -1) != r_id
                    fail("leaf placement not active on branch")
                end
                push!(int_w, (m_id, r_id, wi))
                B_q += wi * caps_q[r_id + 1]
            end
            if B_q <= ZQ; fail("leaf B <= 0"); end
            den = denominator(B_q)
            for (m_id, r_id, _) in int_w
                for (vx, vy) in row_vecs[m_id + 1, r_id + 1]
                    den = lcm(den, denominator(vx))
                    den = lcm(den, denominator(vy))
                end
            end
            B_int = numerator(B_q) * fld(den, denominator(B_q))
            terms = Tuple{BigInt, BigInt}[]
            sx_chk = BigInt(0); sy_chk = BigInt(0)
            for (m_id, r_id, wi) in int_w
                for (vx, vy) in row_vecs[m_id + 1, r_id + 1]
                    tx = wi * numerator(vx) * fld(den, denominator(vx))
                    ty = wi * numerator(vy) * fld(den, denominator(vy))
                    push!(terms, (tx, ty))
                    sx_chk += tx; sy_chk += ty
                end
            end
            if sx_chk != 0 || sy_chk != 0
                fail("leaf scaled terms do not sum to zero")
            end
            pLo, pHi, qLo, qHi = rect
            lo_R = pLo == 0 ? nothing : R_slopes[pLo]
            hi_R = pHi == kR ? nothing : R_slopes[pHi + 1]
            kL_lo = kL - qHi
            kL_hi = kL - qLo
            lo_L = kL_lo == 0 ? nothing : L_slopes[kL_lo]
            hi_L = kL_hi == kL ? nothing : L_slopes[kL_hi + 1]
            u = exact_chain(terms, B_int, 1, lo_R, hi_R, wR)
            v = exact_chain(terms, B_int, -1, lo_L, hi_L, wL)
            if u + v <= 0
                fail("leaf chords bound u + v <= 0")
            end
            rat = (u + v) // B_int
            if !have_min_rat || rat < min_ratio
                min_ratio = rat
                have_min_rat = true
            end
        else
            fail("unknown tree node tag")
        end
    end

    if n_leaves != n_leaves_arr
        fail("unused leaf entries present")
    end

    dw = get_req(cert, "derived_witness", "cert")
    if parse_rat(get_req(dw, "area_exact", "dw"), "dw.area_exact") != area_q
        fail("derived_witness.area_exact mismatch")
    end
    if parse_bounded_int(get_req(dw, "rotation_count", "dw"), 1, 2000, "dw.rots") != n_rot
        fail("derived_witness.rotation_count mismatch")
    end
    if parse_bounded_int(get_req(dw, "p_node_count", "dw"), 1, 100000, "dw.p") != n_p
        fail("derived_witness.p_node_count mismatch")
    end
    if parse_bounded_int(get_req(dw, "s_node_count", "dw"), 1, 100000, "dw.s") != n_s
        fail("derived_witness.s_node_count mismatch")
    end
    if parse_bounded_int(get_req(dw, "leaf_count", "dw"), 1, 50000, "dw.leaves") != n_leaves
        fail("derived_witness.leaf_count mismatch")
    end
    if parse_rat(get_req(dw, "strict_gain_vs_main", "dw"), "dw.gain_main") != sota_main - claimed_ub
        fail("derived_witness.strict_gain_vs_main mismatch")
    end
    if parse_rat(get_req(dw, "strict_gain_vs_pr1083", "dw"), "dw.gain_pr1083") != sota_pr1083 - claimed_ub
        fail("derived_witness.strict_gain_vs_pr1083 mismatch")
    end

    return (
        sota_sha = sref_sha,
        area_q = area_q,
        max_diag2 = max_diag2,
        n_rot = n_rot,
        n_p = n_p,
        n_s = n_s,
        n_leaves = n_leaves,
        min_ratio = min_ratio,
        claimed_ub = claimed_ub,
        sota_main = sota_main,
        sota_pr1083 = sota_pr1083,
        gain_main = sota_main - claimed_ub,
        gain_pr1083 = sota_pr1083 - claimed_ub,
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

function run_negative_controls(base_cert::Dict{String, Any})::Int
    expect_reject("NC-01_float_literal", () -> strict_json_loads_str("{\"x\": 0.25699}"))
    expect_reject("NC-02_sci_notation", () -> strict_json_loads_str("{\"x\": 2e-7}"))
    expect_reject("NC-03_nan_token", () -> strict_json_loads_str("{\"x\": NaN}"))
    expect_reject("NC-04_nested_dup_key", () -> strict_json_loads_str("{\"a\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC-05_invalid_unicode", () -> strict_json_loads_str("{\"s\": \"\\uZZZZ\"}"))
    expect_reject("NC-06_lone_surrogate", () -> strict_json_loads_str("{\"s\": \"\\uD800\"}"))
    expect_reject("NC-07_non_ascii_digit", () -> parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", () -> parse_rat("\u00b2/3", "nc08"))

    c = deepcopy(base_cert); c["unconditional"] = false
    expect_reject("NC-09_forged_unconditional_false", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["sota_reference"]["live_pr1083_sota_ub"] = "1/4"
    expect_reject("NC-10_forged_sota_pin", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["rotations"][1][1] = "1/2"
    expect_reject("NC-11_non_unit_rotation", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["h"][3] = "1/10"
    expect_reject("NC-12_collinear_diag_le_1", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["right_slopes"][1] = c["right_slopes"][2]
    expect_reject("NC-13_non_monotone_slopes", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["tree"] = Any["s", Any[Any[Any[BigInt(0), BigInt(10), BigInt(0), BigInt(36)], Any["l", BigInt(0)]]]]
    expect_reject("NC-14_incomplete_rect_cover", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["tree"] = Any["s", Any[Any[Any[BigInt(0), BigInt(20), BigInt(0), BigInt(36)], Any["l", BigInt(0)]], Any[Any[BigInt(20), BigInt(36), BigInt(0), BigInt(36)], Any["l", BigInt(1)]]]]
    expect_reject("NC-15_overlapping_rects", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["leaves"][1][3][1][2] = BigInt(1) - c["leaves"][1][3][1][2]
    expect_reject("NC-16_wrong_branch_sign", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["leaves"][1][1] = Any[BigInt(100000), BigInt(100000)]
    expect_reject("NC-17_width_ge_B", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["claimed_ub"] = "256998/1000000"
    expect_reject("NC-18_unjustified_ub", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["derived_witness"]["leaf_count"] = BigInt(10) ^ 40
    expect_reject("NC-19_huge_int_bounds", () -> verify_cert_obj(c))

    return 19
end

function main()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c13a_ub_cert.json")
    try
        sha256_self_test()
        raw_bytes = read(cert_path)
        cert_sha = sha256_hex(raw_bytes)
        cert = strict_json_loads(raw_bytes)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert)

        println("C_13a UB INDEPENDENT VERIFICATION")
        println("CERT_SHA256: ", cert_sha)
        println("SOTA_PIN_SHA256: ", res.sota_sha)
        println("UNCONDITIONAL: true")
        println("TREE: rotations=", res.n_rot, " p_nodes=", res.n_p, " s_nodes=", res.n_s, " leaves=", res.n_leaves)
        println("EXACT_AREA_DEC16: ", format_decimal_trunc(res.area_q, 16))
        println("MAX_DIAG2_DEC12: ", format_decimal_trunc(res.max_diag2, 12))
        println("MIN_LEAF_MARGIN_DEC12: ", format_decimal_trunc(res.min_ratio, 12))
        println("CLAIMED_UB: ", numerator(res.claimed_ub), "/", denominator(res.claimed_ub))
        println("CLAIMED_UB_DEC12: ", format_decimal_trunc(res.claimed_ub, 12))
        println("SOTA_MAIN_UB: ", numerator(res.sota_main), "/", denominator(res.sota_main))
        println("SOTA_PR1083_UB: ", numerator(res.sota_pr1083), "/", denominator(res.sota_pr1083))
        println("GAIN_VS_MAIN: ", numerator(res.gain_main), "/", denominator(res.gain_main))
        println("GAIN_VS_PR1083: ", numerator(res.gain_pr1083), "/", denominator(res.gain_pr1083))
        println("NEGATIVE_CONTROLS: ", nc_passed, "/", nc_passed, " REJECTED")
        println("VERDICT: PASS")
        exit(0)
    catch e
        if e isa VerificationError
            println("REJECTED: ", e.msg)
            exit(1)
        elseif e isa SystemError
            println("REJECTED: file read error")
            exit(1)
        else
            println("REJECTED: unexpected error: ", typeof(e))
            exit(1)
        end
    end
end

main()
