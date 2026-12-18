#!/usr/bin/env julia
# Independent zero-float verifier (Engine 2: pure Base Julia, 0 using/import) for WR #79 (C_84b UB).
# Certifies C_84b <= 37979247/20000000 = 1.89896235 < 1.898963 (PR #1105) < 1.89896792 (PR #1060) < 1.898969 ([SDP2026c], main).
# Conditional on Apache-2.0 [SDP2026c] Lean 4 bridge + 1-line adapted RealPlace.credit_min (credit(1) >= 1/8 => loss(1) = 7*ln(2) <= 5).
# Zero floats, zero BigFloat, zero setrounding, zero @assert, zero using/import.
# Every Int(...) narrowing cast is guarded by parse_bounded_int!

const MAX_JSON_DEPTH = 64
const MAX_INT_DIGITS = 2000
const MAX_RAT_LEN = 4096
const D_PREC = BigInt(10) ^ 20
const D_TAN = BigInt(10) ^ 12
const PINNED_BRIDGE_SHA256 = "6a1f112152c3c9ec47371c65bef0d04e76286dc6dfda95160e5f92626370f8ca"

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
# Strict Zero-Float RFC-8259 JSON Parser (pure Base Julia, byte-indexed UTF-8)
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
# Exact Zero-Float Outward-Rounded Elementary Bounds & Polynomial Primitives
# ---------------------------------------------------------------------------
const RQ = Rational{BigInt}
const ZQ = BigInt(0) // BigInt(1)
const OQ = BigInt(1) // BigInt(1)

floor_rat(x::RQ, dp::BigInt = D_PREC)::RQ = fld(numerator(x) * dp, denominator(x)) // dp
ceil_rat(x::RQ, dp::BigInt = D_PREC)::RQ = (-fld(-numerator(x) * dp, denominator(x))) // dp

const LN2_CACHE = RQ[ZQ, ZQ]
const LN2_INIT = Ref(false)

function atanh_ln_bounds(x::RQ, terms::Int = 16)::Tuple{RQ, RQ}
    if x <= ZQ
        fail("atanh_ln_bounds requires x > 0")
    end
    if x == OQ
        return (ZQ, ZQ)
    end
    if x < OQ
        lo, hi = atanh_ln_bounds(OQ / x, terms)
        return (-hi, -lo)
    end
    p2 = 0
    z = x
    while z > BigInt(2) // BigInt(1)
        z = z / 2
        p2 += 1
    end
    z_lo = floor_rat(z, D_PREC)
    z_hi = ceil_rat(z, D_PREC)
    if z_lo < OQ
        z_lo = OQ
    end
    function atanh_series(zv::RQ, is_hi::Bool)::RQ
        y = (zv - OQ) / (zv + OQ)
        y2 = y * y
        acc = ZQ
        yp = y
        for k in 0:(terms - 1)
            tk = yp / (2 * k + 1)
            acc = is_hi ? ceil_rat(acc + tk, D_PREC) : floor_rat(acc + tk, D_PREC)
            yp = is_hi ? ceil_rat(yp * y2, D_PREC) : floor_rat(yp * y2, D_PREC)
        end
        if !is_hi
            return BigInt(2) * acc
        end
        rem = ceil_rat(yp / (BigInt(2 * terms + 1) * (OQ - y2)), D_PREC)
        return BigInt(2) * (acc + rem)
    end
    lo_z = atanh_series(z_lo, false)
    hi_z = atanh_series(z_hi, true)
    if p2 == 0
        return (lo_z, hi_z)
    end
    if !LN2_INIT[]
        y2 = BigInt(1) // BigInt(3)
        y22 = BigInt(1) // BigInt(9)
        a2 = ZQ
        yp = y2
        for k in 0:21
            a2 += yp / (2 * k + 1)
            yp *= y22
        end
        LN2_CACHE[1] = floor_rat(BigInt(2) * a2, D_PREC)
        LN2_CACHE[2] = ceil_rat(BigInt(2) * (a2 + yp / (BigInt(45) * (OQ - y22))), D_PREC)
        LN2_INIT[] = true
    end
    return (lo_z + BigInt(p2) * LN2_CACHE[1], hi_z + BigInt(p2) * LN2_CACHE[2])
end

function exp_pos_bounds(x::RQ, terms::Int = 16)::Tuple{RQ, RQ}
    if x < ZQ
        fail("exp_pos_bounds requires x >= 0")
    end
    if x == ZQ
        return (OQ, OQ)
    end
    m = 0
    z = x
    half = BigInt(1) // BigInt(2)
    while z > half
        z = z / 2
        m += 1
    end
    al = ZQ; ah = ZQ; tl = OQ; th = OQ
    for k in 0:(terms - 1)
        al += tl; ah += th
        tl = floor_rat(tl * z / (k + 1), D_PREC)
        th = ceil_rat(th * z / (k + 1), D_PREC)
    end
    lo = floor_rat(al, D_PREC)
    hi = ceil_rat(ah + BigInt(2) * th, D_PREC)
    for _ in 1:m
        lo = floor_rat(lo * lo, D_PREC)
        hi = ceil_rat(hi * hi, D_PREC)
    end
    return (lo, hi)
end

function exp_neg_bounds(x::RQ, terms::Int = 16)::Tuple{RQ, RQ}
    if x < ZQ
        fail("exp_neg_bounds requires x >= 0")
    end
    if x > BigInt(45) // BigInt(1)
        lp, _ = exp_pos_bounds(BigInt(45) // BigInt(1), terms)
        return (ZQ, ceil_rat(OQ / lp, D_PREC))
    end
    lp, hp = exp_pos_bounds(x, terms)
    return (floor_rat(OQ / hp, D_PREC), ceil_rat(OQ / lp, D_PREC))
end

function root23_bounds(q::RQ, prec_den::BigInt)::Tuple{RQ, RQ}
    if q <= ZQ
        fail("root23_bounds requires q > 0")
    end
    tn = numerator(q) * (prec_den ^ 23)
    td = denominator(q)
    lo_i = BigInt(0)
    hi_i = max(BigInt(2), prec_den)
    while (hi_i ^ 23) * td <= tn
        hi_i *= 2
    end
    while lo_i + 1 < hi_i
        mid = fld(lo_i + hi_i, BigInt(2))
        if (mid ^ 23) * td <= tn
            lo_i = mid
        else
            hi_i = mid
        end
    end
    return (lo_i // prec_den, hi_i // prec_den)
end

function p_add(p::Vector{RQ}, q::Vector{RQ})::Vector{RQ}
    n = max(length(p), length(q))
    out = Vector{RQ}(undef, n)
    for i in 1:n
        out[i] = (i <= length(p) ? p[i] : ZQ) + (i <= length(q) ? q[i] : ZQ)
    end
    return out
end

function p_mul(p::Vector{RQ}, q::Vector{RQ})::Vector{RQ}
    out = fill(ZQ, length(p) + length(q) - 1)
    for i in eachindex(p)
        a_ = p[i]
        if a_ == ZQ; continue; end
        for j in eachindex(q)
            out[i + j - 1] += a_ * q[j]
        end
    end
    return out
end

function p_pow(p::Vector{RQ}, k::Int)::Vector{RQ}
    res = RQ[OQ]
    for _ in 1:k
        res = p_mul(res, p)
    end
    return res
end

p_scale(p::Vector{RQ}, c_::RQ)::Vector{RQ} = RQ[c_ * x for x in p]

function mobius_poly_nonneg(num_poly::Vector{RQ}, a_lo::RQ, a_hi)::Bool
    deg = length(num_poly) - 1
    while deg > 0 && num_poly[deg + 1] == ZQ
        deg -= 1
    end
    poly = num_poly[1:(deg + 1)]
    if a_hi === nothing
        res = RQ[ZQ]
        xp = RQ[OQ]
        lin = RQ[a_lo, OQ]
        for c_ in poly
            res = p_add(res, p_scale(xp, c_))
            xp = p_mul(xp, lin)
        end
        return all(x -> x >= ZQ, res)
    end
    res = RQ[ZQ]
    for k in 0:deg
        c_ = poly[k + 1]
        if c_ == ZQ; continue; end
        term = p_mul(p_pow(RQ[a_lo, a_hi], k), p_pow(RQ[OQ, OQ], deg - k))
        res = p_add(res, p_scale(term, c_))
    end
    return all(x -> x >= ZQ, res)
end

function poly_bernstein_max(coeffs::Vector{RQ}, a_v::RQ, b_v::RQ)::RQ
    deg = length(coeffs) - 1
    while deg > 0 && coeffs[deg + 1] == ZQ
        deg -= 1
    end
    h = b_v - a_v
    poly = RQ[coeffs[deg + 1]]
    for k in (deg - 1):-1:0
        nxt = fill(ZQ, length(poly) + 1)
        for i in eachindex(poly)
            ci = poly[i]
            nxt[i] += ci * a_v
            nxt[i + 1] += ci * h
        end
        nxt[1] += coeffs[k + 1]
        poly = nxt
    end
    bern = fill(ZQ, deg + 1)
    for j in 0:deg
        pj = poly[j + 1]
        if pj == ZQ; continue; end
        cdj = binomial(BigInt(deg), BigInt(j))
        for i in j:deg
            bern[i + 1] += pj * (binomial(BigInt(i), BigInt(j)) // cdj)
        end
    end
    mx = bern[1]
    for v in bern
        if v > mx; mx = v; end
    end
    return ceil_rat(mx, D_PREC)
end

# ---------------------------------------------------------------------------
# Core WR #79 (C_84b UB) Certificate Verification
# ---------------------------------------------------------------------------
function verify_cert_obj(cert)
    if !(cert isa Dict{String, Any})
        fail("Top-level certificate must be a JSON object")
    end
    if parse_bounded_int(get_req(cert, "schema_version", "cert"), 1, 1, "schema_version") != 1
        fail("schema_version must be 1")
    end
    if parse_bounded_int(get_req(cert, "wr_number", "cert"), 79, 79, "wr_number") != 79
        fail("wr_number must be 79")
    end
    if get_req(cert, "constant_id", "cert") != "84b"
        fail("constant_id must be '84b'")
    end
    if get_req(cert, "side", "cert") != "upper_bound"
        fail("side must be 'upper_bound'")
    end
    uncond = get_req(cert, "unconditional", "cert")
    if !(uncond isa Bool) || uncond != false
        fail("unconditional must be false for C_84b conditional on [SDP2026c] Lean 4 bridge")
    end

    ub = get_req(cert, "upstream_bridge", "cert")
    if !(ub isa Dict{String, Any})
        fail("upstream_bridge must be an object")
    end
    ub_sha_actual = sha256_str(canonical_json_str(ub))
    ub_sha_decl = get_req(cert, "upstream_bridge_sha256", "cert")
    if ub_sha_decl != PINNED_BRIDGE_SHA256 || ub_sha_actual != PINNED_BRIDGE_SHA256
        fail("upstream_bridge SHA-256 mismatch against pinned [SDP2026c] constants")
    end

    params = get_req(cert, "parameters", "cert")
    if !(params isa Dict{String, Any})
        fail("parameters must be an object")
    end

    R_cut = parse_bounded_int(get_req(params, "R_cut", "params"), 10, 64, "R_cut")
    c = parse_rat(get_req(params, "c", "params"), "c")
    s = parse_rat(get_req(params, "s", "params"), "s")
    D = parse_rat(get_req(params, "D", "params"), "D")
    a = parse_rat(get_req(params, "a", "params"), "a")
    fast = parse_rat(get_req(params, "fast", "params"), "fast")
    B = parse_rat(get_req(params, "B", "params"), "B")
    c_sh = parse_rat(get_req(params, "c_sh", "params"), "c_sh")
    toll = parse_rat(get_req(params, "toll", "params"), "toll")
    plan_J = parse_rat(get_req(params, "plan_J", "params"), "plan_J")
    C_unif = parse_rat(get_req(params, "far_C_unif", "params"), "far_C_unif")
    C_tiny = parse_rat(get_req(params, "far_C_tiny", "params"), "far_C_tiny")
    C_med = parse_rat(get_req(params, "far_C_med", "params"), "far_C_med")
    C_dist = parse_rat(get_req(params, "far_C_dist", "params"), "far_C_dist")
    delta_extra = parse_rat(get_req(params, "delta_extra", "params"), "delta_extra")
    claimed_ub = parse_rat(get_req(params, "claimed_ub", "params"), "claimed_ub")
    sota_main = parse_rat(get_req(params, "sota_main_ub", "params"), "sota_main_ub")
    sota_pr1060 = parse_rat(get_req(params, "sota_pr1060_ub", "params"), "sota_pr1060_ub")
    sota_pr1105 = parse_rat(get_req(params, "sota_pr1105_ub", "params"), "sota_pr1105_ub")

    if c != parse_rat(get_req(ub, "c_fixed", "ub"), "ub.c")
        fail("c must match [SDP2026c] fixed c")
    end
    if s != parse_rat(get_req(ub, "s_fixed", "ub"), "ub.s")
        fail("s must match [SDP2026c] fixed s")
    end
    if D != parse_rat(get_req(ub, "D_fixed", "ub"), "ub.D")
        fail("D must match [SDP2026c] fixed D")
    end
    fast_cap = parse_rat(get_req(ub, "fast_cap", "ub"), "ub.fast_cap")
    if fast <= ZQ || fast > fast_cap
        fail("fast rate cap exceeds [SDP2026c] room bound")
    end
    if a <= ZQ || a > OQ
        fail("Plan.ha' failed: a must satisfy 0 < a <= 1")
    end
    if B <= ZQ || plan_J <= ZQ
        fail("B, plan_J must be positive")
    end
    # Adapted RealPlace.credit_min: credit(1) = B*(1/s - a^2/(s+2)) >= 1/8 => loss(1) = 7*ln(2) <= 5
    _, ln2_hi = atanh_ln_bounds(BigInt(2) // BigInt(1), 20)
    credit_1 = B * (OQ / s - (a * a) / (s + BigInt(2)))
    credit_min_req = parse_rat(get_req(ub, "credit_min_adapted", "ub"), "ub.credit_min")
    loss_1_budget = parse_rat(get_req(ub, "loss_1_budget", "ub"), "ub.loss_1_budget")
    if credit_min_req < (BigInt(1) // BigInt(8)) || credit_1 < credit_min_req
        fail("RealPlace.credit_min (adapted 1/8) failed: credit(1) < 1/8")
    end
    if BigInt(7) * ln2_hi > loss_1_budget
        fail("RealPlace.loss(1) = 7*ln(2) exceeds loss_1_budget")
    end

    rates_raw = get_req(params, "rates", "params")
    fees_raw = get_req(params, "fees", "params")
    u_raw = get_req(params, "u_coeffs", "params")
    if !(rates_raw isa Vector) || !(fees_raw isa Vector) || !(u_raw isa Vector)
        fail("rates, fees, u_coeffs must be lists")
    end
    if length(rates_raw) == 0 || length(rates_raw) != length(fees_raw) || length(rates_raw) > 32
        fail("invalid atom list length")
    end
    if length(u_raw) == 0 || length(u_raw) > 32
        fail("invalid u_coeffs length")
    end
    rates = RQ[parse_rat(rates_raw[i], "rates") for i in eachindex(rates_raw)]
    fees = RQ[parse_rat(fees_raw[i], "fees") for i in eachindex(fees_raw)]
    u_coeffs = RQ[parse_rat(u_raw[i], "u_coeffs") for i in eachindex(u_raw)]
    for i in eachindex(rates)
        if rates[i] <= ZQ || rates[i] > fast
            fail("rate outside (0, fast]")
        end
        if fees[i] <= ZQ
            fail("fee must be positive")
        end
    end

    # 1. Exact Gamma(26/23) bounds & sharper_gamma
    r16_lo, r16_hi = root23_bounds((BigInt(16) ^ 3) // BigInt(1), BigInt(10) ^ 11)
    acc_g = ZQ
    tg = OQ
    for k in 0:79
        acc_g += tg / (s + BigInt(k))
        tg = tg * BigInt(-16) / BigInt(k + 1)
    end
    Sg_lo = acc_g
    Sg_hi = acc_g + tg / (s + BigInt(80))
    _, e16_hi = exp_neg_bounds(BigInt(16) // BigInt(1), 24)
    Gamma_lo = floor_rat(BigInt(16) * r16_lo * Sg_lo, D_PREC)
    Gamma_hi = ceil_rat(BigInt(16) * r16_hi * Sg_hi + BigInt(16) * r16_hi * e16_hi / (BigInt(16) - (s - OQ)), D_PREC)
    if Gamma_lo <= ZQ || Gamma_lo >= Gamma_hi
        fail("Gamma(26/23) enclosure invalid")
    end
    _, ra_hi = root23_bounds(a ^ 3, BigInt(10) ^ 11)
    if a * ra_hi > B * Gamma_lo
        fail("sharper_gamma failed: a^s > B * Gamma(s)")
    end

    # 2. Exact Tail
    slow_fee = ZQ
    for i in eachindex(rates)
        if rates[i] <= a
            slow_fee += fees[i]
        end
    end
    R2 = BigInt(R_cut) * BigInt(R_cut)
    if a * R2 <= s - OQ || B > slow_fee * (a * R2 - (s - OQ))
        fail("Tail inequality failed for z >= R_cut^2")
    end

    # 3. Moments, Toll, Fee, truncZ(8/20), Mean <= -2, Energy <= 10.32, ReserveGap
    k_p = BigInt(2) * s * c
    q_p = BigInt(2) * s - OQ
    m_y = RQ[OQ]
    for i in 0:(length(u_coeffs) + 1)
        push!(m_y, m_y[end] * (k_p - c + BigInt(i)) / (k_p + BigInt(i)))
    end
    avg_stat = c_sh * (OQ - BigInt(2) * m_y[2])
    for idx in 1:length(u_coeffs)
        avg_stat += u_coeffs[idx] * (m_y[idx + 1] - m_y[idx + 2])
    end
    if toll >= ZQ || BigInt(2) * s * (avg_stat + (BigInt(1) // (BigInt(10) ^ 8))) > toll
        fail("toll_le failed")
    end
    base_J = B / (a * (s - OQ))
    total_cost = base_J
    for i in eachindex(rates)
        total_cost += fees[i] / rates[i]
    end
    exp_mtoll_lo = ZQ
    fact_j = BigInt(1)
    mtoll_pow = OQ
    for j in 0:5
        if j > 0
            fact_j *= BigInt(j)
            mtoll_pow *= (-toll)
        end
        exp_mtoll_lo += mtoll_pow / fact_j
    end
    if total_cost > plan_J * exp_mtoll_lo
        fail("Fee inequality failed: total_cost > plan_J * exp(-toll)")
    end
    if plan_J * a - B / (s - OQ) < ZQ
        fail("plan.A < 0")
    end

    function truncZ(nt::Int)::RQ
        tot = ZQ; pk = OQ; p2 = OQ; dc = c; dq = q_p * c
        for j in 0:nt
            tot += (pk / p2) * (OQ / dc + OQ / dq)
            pk *= (k_p + BigInt(j))
            p2 *= BigInt(2)
            dc *= (c + BigInt(j + 1))
            dq *= (q_p * c + BigInt(j + 1))
        end
        return tot
    end

    tz8 = truncZ(8)
    tz20 = truncZ(20)
    _, ek_hi = exp_pos_bounds(k_p * ln2_hi, 16)
    Z_lo8 = floor_rat(tz8 / ek_hi, D_PREC)
    if Z_lo8 < parse_rat(get_req(ub, "sdp2026c_z_lo8_cap", "ub"), "ub.z_lo8")
        fail("Z_lo8 < 17.42")
    end
    mean_rhs = OQ / ((q_p * c) ^ 2) - OQ / (c * c) + k_p
    Z_asym_ub = OQ / (q_p * c) + OQ / c
    if mean_rhs > parse_rat(get_req(ub, "sdp2026c_mean_cap", "ub"), "ub.mean") * Z_asym_ub
        fail("mean <= -2 failed")
    end
    hf_coeff = parse_rat(get_req(ub, "sdp2026c_height_fee_coeff", "ub"), "ub.hf_coeff")
    if BigInt(2) * hf_coeff * Z_asym_ub > plan_J
        fail("Charge.height_fee failed: 2 * (219/1000) * Z_asym_ub > plan_J")
    end
    rm_coeff = parse_rat(get_req(ub, "sdp2026c_ready_mass_coeff", "ub"), "ub.rm_coeff")
    if c * plan_J < rm_coeff * (OQ + OQ / q_p)
        fail("Plan.Ready.mass failed: c * plan_J < (42/100) * (1 + 1/q_p)")
    end
    energy_rhs = q_p / ((q_p * c) ^ 2) + BigInt(2) * s / (OQ + q_p * c) + OQ / (c * c) + BigInt(2) * s / (OQ + c)
    if energy_rhs > parse_rat(get_req(ub, "sdp2026c_energy_cap", "ub"), "ub.energy") * Z_lo8
        fail("energy <= 10.32 failed")
    end

    lnZ_lo_raw, _ = atanh_ln_bounds(tz20, 20)
    _, lnJ_hi = atanh_ln_bounds(plan_J, 20)
    lnJ_cap = parse_rat(get_req(ub, "sdp2026c_rate_ceiling_lnJ_cap", "ub"), "ub.lnJ_cap")
    exp_lnJ_cap_lo, _ = exp_pos_bounds(lnJ_cap, 20)
    if lnJ_hi > lnJ_cap || plan_J > exp_lnJ_cap_lo
        fail("ReserveGap.rate_ceiling failed: plan_J exceeds exp(2081/1000)")
    end
    pi_lo = parse_rat(get_req(ub, "pi_lower_d6", "ub"), "ub.pi_lo")
    _, lnDpi_hi = atanh_ln_bounds(D / pi_lo, 20)
    gap_lb = lnZ_lo_raw - k_p * ln2_hi - (OQ - c) * lnDpi_hi - c * lnJ_hi
    base_gap = parse_rat(get_req(ub, "sdp2026c_fine_gap_baseline", "ub"), "ub.fine_gap")
    rate_ceil = parse_rat(get_req(ub, "sdp2026c_rate_ceiling", "ub"), "ub.rate_ceil")
    base_exp = parse_rat(get_req(ub, "sdp2026c_exponent_baseline", "ub"), "ub.base_exp")
    if delta_extra <= ZQ || base_gap + rate_ceil * delta_extra > gap_lb
        fail("ReserveGap excess insufficient for claimed delta_extra")
    end
    if claimed_ub < base_exp - delta_extra
        fail("claimed_ub tighter than ReserveGap bound")
    end
    if sota_main != parse_rat(get_req(ub, "live_main_sota_ub", "ub"), "ub.main")
        fail("sota_main_ub mismatch")
    end
    if sota_pr1060 != parse_rat(get_req(ub, "live_pr1060_sota_ub", "ub"), "ub.pr1060")
        fail("sota_pr1060_ub mismatch")
    end
    if sota_pr1105 != parse_rat(get_req(ub, "live_pr1105_sota_ub", "ub"), "ub.pr1105")
        fail("sota_pr1105_ub mismatch")
    end
    if claimed_ub >= sota_main || claimed_ub >= sota_pr1060 || claimed_ub >= sota_pr1105
        fail("claimed_ub does not strictly beat live main, PR #1060, and PR #1105")
    end

    # 4. Exact Mobius polynomial Far proof
    deg_u = length(u_coeffs)
    N_poly = RQ[ZQ]
    for idx in 1:deg_u
        N_poly = p_add(N_poly, p_scale(p_pow(RQ[OQ, OQ], deg_u - idx), u_coeffs[idx]))
    end
    while length(N_poly) <= deg_u
        push!(N_poly, ZQ)
    end
    one_p_t_d = p_pow(RQ[OQ, OQ], deg_u)

    if C_unif <= ZQ || C_unif > (BigInt(37) // BigInt(100)) || c_sh > C_unif || c_sh < ZQ
        fail("C_unif / c_sh outside weak_pair lower bound")
    end
    P_unif = p_add(N_poly, p_scale(one_p_t_d, C_unif))
    if !mobius_poly_nonneg(P_unif, ZQ, OQ) ||
       !mobius_poly_nonneg(P_unif, OQ, BigInt(3) // BigInt(1)) ||
       !mobius_poly_nonneg(P_unif, BigInt(3) // BigInt(1), nothing)
        fail("Far uniform Mobius nonnegativity failed")
    end
    P_tiny = p_add(N_poly, p_scale(one_p_t_d, -C_tiny))
    if C_tiny <= ZQ || !mobius_poly_nonneg(P_tiny, ZQ, BigInt(1) // BigInt(25))
        fail("Far tiny Mobius nonnegativity failed")
    end
    if !mobius_poly_nonneg(N_poly, ZQ, BigInt(1) // BigInt(9))
        fail("Far small Mobius nonnegativity failed")
    end
    tN_poly = vcat(RQ[ZQ], N_poly)
    u_half_sq = (BigInt(R_cut) // BigInt(2)) ^ 2
    u_dist_sq = ((BigInt(R_cut) // BigInt(1)) - (BigInt(1) // BigInt(3))) ^ 2
    t_dist = fld(numerator(u_dist_sq), denominator(u_dist_sq)) // BigInt(1)
    if C_med <= ZQ || !mobius_poly_nonneg(p_add(tN_poly, p_scale(one_p_t_d, C_med)), u_half_sq, nothing)
        fail("Far medium Mobius nonnegativity failed")
    end
    if C_dist <= ZQ || !mobius_poly_nonneg(p_add(tN_poly, p_scale(one_p_t_d, C_dist)), t_dist, nothing)
        fail("Far distant Mobius nonnegativity failed")
    end

    c1_den = OQ + C_tiny + BigInt(2) * c_sh
    if c1_den <= ZQ
        fail("Far case 1 denominator nonpositive")
    end
    case1 = OQ - OQ / c1_den - (BigInt(26) // BigInt(25)) * C_dist - BigInt(2) * c_sh
    uv2 = ((BigInt(R_cut) // BigInt(1)) - (BigInt(1) // BigInt(3))) * (BigInt(1) // BigInt(5))
    case2 = (uv2 - OQ) ^ 2 - (BigInt(10) // BigInt(9)) * C_dist + BigInt(2) * c_sh * (uv2 * uv2 - OQ)
    uv3 = ((BigInt(R_cut) // BigInt(1)) - (BigInt(1) // BigInt(3))) * (BigInt(1) // BigInt(3))
    if uv2 <= OQ || uv3 <= OQ
        fail("Far case uv threshold invalid")
    end
    case3 = ((uv3 - OQ) / uv3) ^ 2 -
            C_med * (OQ / (uv3 * uv3) + OQ / u_half_sq) -
            C_unif * (OQ + OQ / u_half_sq) +
            BigInt(2) * c_sh * (OQ - OQ / (uv3 * uv3))
    if case1 <= ZQ || case2 <= ZQ || case3 <= ZQ
        fail("Far ordered case inequality failed")
    end

    # 5. Exact Compact Cover over [0, R_cut]^2 cap {u + v <= R_cut}
    grid_raw = get_req(cert, "compact_grid_points", "cert")
    if !(grid_raw isa Vector) || length(grid_raw) < 2 || length(grid_raw) > 2000
        fail("compact_grid_points invalid length")
    end
    pts = RQ[parse_rat(grid_raw[i], "grid") for i in eachindex(grid_raw)]
    R_q = BigInt(R_cut) // BigInt(1)
    if pts[1] != ZQ || pts[end] != R_q
        fail("compact_grid_points must span [0, R_cut]")
    end
    for i in 1:(length(pts) - 1)
        if pts[i] >= pts[i + 1]
            fail("compact_grid_points must be strictly increasing")
        end
    end

    A_y = fill(ZQ, length(u_coeffs) + 3)
    A_y[1] += c_sh
    A_y[2] -= BigInt(2) * c_sh
    for m_i in 0:(length(u_coeffs) - 1)
        ck = u_coeffs[m_i + 1]
        A_y[m_i + 2] += ck
        A_y[m_i + 3] -= ck
    end
    D_y = fill(ZQ, length(A_y) + 2)
    D_y[2] -= BigInt(2) // BigInt(1)
    D_y[3] += BigInt(4) // BigInt(1)
    for r_i in 1:(length(A_y) - 1)
        Ar = A_y[r_i + 1]
        if Ar == ZQ; continue; end
        D_y[r_i + 2] += Ar * BigInt(2 * r_i * (2 * r_i + 1))
        D_y[r_i + 3] -= Ar * BigInt(4 * r_i * (r_i + 1))
    end

    function f_val_lo(u::RQ)::RQ
        ln_lo, _ = atanh_ln_bounds(OQ + u * u, 16)
        y = OQ / (OQ + u * u)
        val = ZQ
        yp = OQ
        for Ar in A_y
            val += Ar * yp
            yp *= y
        end
        return floor_rat(ln_lo + val, D_PREC)
    end

    function major_interval(z0::RQ)::Tuple{RQ, RQ, RQ, RQ}
        X = a * z0
        if X == ZQ
            S0_lo = OQ / s; S0_hi = S0_lo
            S1_lo = OQ / (s + OQ); S1_hi = S1_lo
        elseif X <= BigInt(10) // BigInt(1)
            acc0 = ZQ; acc1 = ZQ; tk = OQ
            for k in 0:45
                acc0 += tk / (s + BigInt(k))
                acc1 += tk / (s + BigInt(1 + k))
                tk = tk * (-X) / BigInt(k + 1)
            end
            S0_lo = acc0; S0_hi = acc0 + tk / (s + BigInt(46))
            S1_lo = acc1; S1_hi = acc1 + tk / (s + BigInt(47))
        else
            rx_lo, rx_hi = root23_bounds(X ^ 3, BigInt(10) ^ 10)
            Xps_lo = X * rx_lo; Xps_hi = X * rx_hi
            _, eX_hi = exp_neg_bounds(X, 18)
            S0_lo = Gamma_lo / Xps_hi - eX_hi / (X - (s - OQ))
            S0_hi = Gamma_hi / Xps_lo
            S1_lo = s * Gamma_lo / (X * Xps_hi) - eX_hi * (OQ + s / (X - s)) / X
            S1_hi = s * Gamma_hi / (X * Xps_lo)
        end
        M_lo = B * S0_lo; M_hi = B * S0_hi
        Mp_lo = B * a * S1_lo; Mp_hi = B * a * S1_hi
        for idx in eachindex(rates)
            el, eh = exp_neg_bounds(rates[idx] * z0, 16)
            M_lo += fees[idx] * el
            M_hi += fees[idx] * eh
            Mp_lo += fees[idx] * rates[idx] * el
            Mp_hi += fees[idx] * rates[idx] * eh
        end
        return (floor_rat(M_lo, D_PREC), ceil_rat(M_hi, D_PREC),
                floor_rat(Mp_lo, D_PREC), ceil_rat(Mp_hi, D_PREC))
    end

    f_nodes = RQ[f_val_lo(u) for u in pts]
    pcs = Vector{NTuple{4, RQ}}(undef, length(pts) - 1)
    for i in 1:(length(pts) - 1)
        l_u = pts[i]; r_u = pts[i + 1]
        d2_ub = poly_bernstein_max(D_y, OQ / (OQ + r_u * r_u), OQ / (OQ + l_u * l_u))
        sag = d2_ub > ZQ ? ceil_rat(d2_ub * (r_u - l_u) * (r_u - l_u) / BigInt(8), D_PREC) : ZQ
        pcs[i] = (l_u, r_u, f_nodes[i] - sag, f_nodes[i + 1] - sag)
    end

    tan_cache = Dict{RQ, NTuple{4, RQ}}()

    function snap_x(xc::RQ)::RQ
        sc = xc <= (BigInt(2) // BigInt(1)) ? BigInt(256) : (xc <= (BigInt(6) // BigInt(1)) ? BigInt(64) : BigInt(32))
        num = fld(BigInt(2) * numerator(xc) * sc + denominator(xc), BigInt(2) * denominator(xc))
        return num // sc
    end

    function get_tan(xs::RQ)::NTuple{4, RQ}
        if !haskey(tan_cache, xs)
            z0 = xs * xs
            ml, mh, mpl, mph = major_interval(z0)
            if ml <= ZQ || mh <= ZQ || mpl <= ZQ || mph <= ZQ
                fail("major_interval nonpositive")
            end
            c0, _ = atanh_ln_bounds(ml, 16)
            m_lo = floor_rat(-mph / ml, D_TAN)
            m_hi = ceil_rat(-mpl / mh, D_TAN)
            if !(m_lo <= m_hi && m_hi < ZQ)
                fail("tangent slopes invalid")
            end
            tan_cache[xs] = (z0, floor_rat(c0, D_TAN), m_lo, m_hi)
        end
        return tan_cache[xs]
    end

    n_cells = 0
    corners = NTuple{4, RQ}[]
    for i in 1:length(pcs)
        li, ri, yi, zi = pcs[i]
        for j in i:length(pcs)
            lj, rj, yj, zj = pcs[j]
            if li + lj > R_q
                break
            end
            n_cells += 1
            xc = (li + ri + lj + rj) / BigInt(2)
            if xc > R_q; xc = R_q; end
            z0, c0, m_lo, m_hi = get_tan(snap_x(xc))
            empty!(corners)
            for (u_v, fu) in ((li, yi), (ri, zi))
                for (v_v, fv) in ((lj, yj), (rj, zj))
                    if u_v + v_v <= R_q
                        push!(corners, (u_v, v_v, fu, fv))
                    end
                end
            end
            if ri + rj > R_q
                for (u_v, fu) in ((li, yi), (ri, zi))
                    v_v = R_q - u_v
                    if lj < v_v < rj
                        push!(corners, (u_v, v_v, fu, yj + (zj - yj) * (v_v - lj) / (rj - lj)))
                    end
                end
                for (v_v, fv) in ((lj, yj), (rj, zj))
                    u_v = R_q - v_v
                    if li < u_v < ri
                        push!(corners, (u_v, v_v, yi + (zi - yi) * (u_v - li) / (ri - li), fv))
                    end
                end
            end
            if isempty(corners)
                fail("empty compact cell")
            end
            for (u_v, v_v, fu, fv) in corners
                dz = (u_v + v_v) ^ 2 - z0
                s_base = -s * (fu + fv) - c0
                if s_base - m_lo * dz > ZQ || s_base - m_hi * dz > ZQ
                    fail("compact cell failed double-slope convexity check")
                end
            end
        end
    end

    dw = get_req(cert, "derived_witness", "cert")
    if parse_bounded_int(get_req(dw, "interval_count", "dw"), 1, 2000, "dw.intervals") != length(pcs)
        fail("derived_witness.interval_count mismatch")
    end
    if parse_bounded_int(get_req(dw, "compact_cell_count", "dw"), 1, 2000000, "dw.cells") != n_cells
        fail("derived_witness.compact_cell_count mismatch")
    end
    if parse_bounded_int(get_req(dw, "tangent_count", "dw"), 1, 2000, "dw.tangents") != length(tan_cache)
        fail("derived_witness.tangent_count mismatch")
    end
    if parse_rat(get_req(dw, "strict_gain_vs_main", "dw"), "dw.gain_main") != sota_main - claimed_ub
        fail("derived_witness.strict_gain_vs_main mismatch")
    end
    if parse_rat(get_req(dw, "strict_gain_vs_pr1060", "dw"), "dw.gain_pr1060") != sota_pr1060 - claimed_ub
        fail("derived_witness.strict_gain_vs_pr1060 mismatch")
    end
    if parse_rat(get_req(dw, "strict_gain_vs_pr1105", "dw"), "dw.gain_pr1105") != sota_pr1105 - claimed_ub
        fail("derived_witness.strict_gain_vs_pr1105 mismatch")
    end

    return (
        bridge_sha = ub_sha_actual,
        intervals = length(pcs),
        cells = n_cells,
        tangents = length(tan_cache),
        credit_1 = credit_1,
        plan_J = plan_J,
        gap_lb = gap_lb,
        claimed_ub = claimed_ub,
        sota_main = sota_main,
        sota_pr1060 = sota_pr1060,
        sota_pr1105 = sota_pr1105,
        gain_main = sota_main - claimed_ub,
        gain_pr1060 = sota_pr1060 - claimed_ub,
        gain_pr1105 = sota_pr1105 - claimed_ub,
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
    expect_reject("NC-01_float_literal", () -> strict_json_loads_str("{\"x\": 1.8989}"))
    expect_reject("NC-02_sci_notation", () -> strict_json_loads_str("{\"x\": 1e-6}"))
    expect_reject("NC-03_nan_token", () -> strict_json_loads_str("{\"x\": NaN}"))
    expect_reject("NC-04_nested_dup_key", () -> strict_json_loads_str("{\"a\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC-05_invalid_unicode", () -> strict_json_loads_str("{\"s\": \"\\uZZZZ\"}"))
    expect_reject("NC-06_lone_surrogate", () -> strict_json_loads_str("{\"s\": \"\\uD800\"}"))
    expect_reject("NC-07_non_ascii_digit", () -> parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", () -> parse_rat("\u00b2/3", "nc08"))

    c = deepcopy(base_cert); c["unconditional"] = true
    expect_reject("NC-09_forged_unconditional_true", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["upstream_bridge"]["fast_cap"] = "7/1"
    expect_reject("NC-10_forged_bridge_pin", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["fast"] = "7/1"
    expect_reject("NC-11_fast_exceeds_6", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["B"] = "1/10"
    expect_reject("NC-12_sharper_gamma_fail", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["fees"] = Any["1/1000000" for _ in c["parameters"]["fees"]]
    expect_reject("NC-13_tail_fail", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["toll"] = "-1/10"
    expect_reject("NC-14_toll_fail", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["plan_J"] = "7/1"
    expect_reject("NC-15_fee_fail", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["far_C_tiny"] = "5/1"
    expect_reject("NC-16_far_mobius_fail", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["compact_grid_points"] = Any["0/1", "9/1", "18/1"]
    expect_reject("NC-17_compact_cell_fail", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["claimed_ub"] = "1898960/1000000"
    expect_reject("NC-18_unjustified_ub", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["derived_witness"]["compact_cell_count"] = BigInt(10) ^ 40
    expect_reject("NC-19_huge_int_bounds", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["a"] = "1/10"; c["parameters"]["B"] = "78805/1000000"
    expect_reject("NC-20_broken_credit_min", () -> verify_cert_obj(c))

    return 20
end

function main()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c84b_ub_cert.json")
    try
        sha256_self_test()
        raw_bytes = read(cert_path)
        cert_sha = sha256_hex(raw_bytes)
        cert = strict_json_loads(raw_bytes)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert)

        println("C_84b UB INDEPENDENT VERIFICATION")
        println("CERT_SHA256: ", cert_sha)
        println("BRIDGE_PIN_SHA256: ", res.bridge_sha)
        println("UNCONDITIONAL: false")
        println("COMPACT_COVER: intervals=", res.intervals, " cells=", res.cells, " tangents=", res.tangents)
        println("CREDIT_1_DEC12: ", format_decimal_trunc(res.credit_1, 12))
        println("PLAN_J_DEC12: ", format_decimal_trunc(res.plan_J, 12))
        println("GAP_LB_DEC12: ", format_decimal_trunc(res.gap_lb, 12))
        println("CLAIMED_UB: ", numerator(res.claimed_ub), "/", denominator(res.claimed_ub))
        println("CLAIMED_UB_DEC12: ", format_decimal_trunc(res.claimed_ub, 12))
        println("SOTA_MAIN_UB: ", numerator(res.sota_main), "/", denominator(res.sota_main))
        println("SOTA_PR1060_UB: ", numerator(res.sota_pr1060), "/", denominator(res.sota_pr1060))
        println("SOTA_PR1105_UB: ", numerator(res.sota_pr1105), "/", denominator(res.sota_pr1105))
        println("GAIN_VS_MAIN: ", numerator(res.gain_main), "/", denominator(res.gain_main))
        println("GAIN_VS_PR1060: ", numerator(res.gain_pr1060), "/", denominator(res.gain_pr1060))
        println("GAIN_VS_PR1105: ", numerator(res.gain_pr1105), "/", denominator(res.gain_pr1105))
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
