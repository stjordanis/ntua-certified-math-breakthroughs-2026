#!/usr/bin/env julia
# Independent zero-float verifier (Engine 2: pure Base Julia, 0 using/import) for WR #80 (C_4c UB).
# Certifies C_4c <= 250533219486/100000000000 = 2.50533219486 < 2.505332195455 (PR #1106) < 2.505332197002 (PR #1055) < 2.505332199 ([Don2026-4c3], main).
# 100% UNCONDITIONAL self-contained exact rational continuum fixed-point certificate at n = 147,456.
# Zero floats, zero BigFloat, zero setrounding, zero @assert, zero using/import.

const MAX_JSON_DEPTH = 64
const MAX_INT_DIGITS = 2000
const MAX_RAT_LEN = 4096
const PINNED_SOTA_SHA256 = "304ca871cdab1981ab51f02b9678b510cf9cc763b142d6cff361a83bc1195270"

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

function parse_bounded_i128(val, lo::Int128, hi::Int128, label::String)::Int128
    if !(val isa BigInt)
        fail(label * ": expected raw JSON integer")
    end
    if val < BigInt(lo) || val > BigInt(hi)
        fail(label * ": integer out of Int128 bounds")
    end
    return Int128(val)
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

const RQ = Rational{BigInt}
const ZQ = BigInt(0) // BigInt(1)
const OQ = BigInt(1) // BigInt(1)

floor_q_int(x::RQ)::Int = parse_bounded_int(fld(numerator(x), denominator(x)), -10^9, 10^9, "floor_q")
ceil_q_int(x::RQ)::Int = parse_bounded_int(-fld(-numerator(x), denominator(x)), -10^9, 10^9, "ceil_q")

function atanh_ln_bounds(x::RQ, terms::Int = 24)::Tuple{RQ, RQ}
    if x <= OQ
        fail("atanh_ln_bounds requires x > 1")
    end
    y = (x - OQ) / (x + OQ)
    y2 = y * y
    s_acc = ZQ
    yp = y
    for k in 0:(terms - 1)
        s_acc += yp / BigInt(2 * k + 1)
        yp *= y2
    end
    return (BigInt(2) * s_acc, BigInt(2) * (s_acc + yp / (BigInt(2 * terms + 1) * (OQ - y2))))
end

# ---------------------------------------------------------------------------
# Core WR #80 (C_4c UB) Continuum Fixed-Point Verification
# ---------------------------------------------------------------------------
function verify_cert_obj(cert)
    if !(cert isa Dict{String, Any})
        fail("Top-level certificate must be a JSON object")
    end
    if parse_bounded_int(get_req(cert, "schema_version", "cert"), 1, 1, "schema_version") != 1
        fail("schema_version must be 1")
    end
    if parse_bounded_int(get_req(cert, "wr_number", "cert"), 80, 80, "wr_number") != 80
        fail("wr_number must be 80")
    end
    if get_req(cert, "constant_id", "cert") != "4c"
        fail("constant_id must be '4c'")
    end
    if get_req(cert, "side", "cert") != "upper_bound"
        fail("side must be 'upper_bound'")
    end
    uncond = get_req(cert, "unconditional", "cert")
    if !(uncond isa Bool) || uncond != true
        fail("unconditional must be true for C_4c self-contained continuum certificate")
    end

    sref = get_req(cert, "sota_reference", "cert")
    if !(sref isa Dict{String, Any})
        fail("sota_reference must be an object")
    end
    sref_sha = sha256_str(canonical_json_str(sref))
    if get_req(cert, "sota_reference_sha256", "cert") != PINNED_SOTA_SHA256 || sref_sha != PINNED_SOTA_SHA256
        fail("sota_reference SHA-256 mismatch")
    end

    p = get_req(cert, "parameters", "cert")
    n = parse_bounded_int(get_req(p, "n", "p"), 3000, 1000000, "p.n")
    j0 = parse_bounded_int(get_req(p, "j0", "p"), 1, n - 1, "p.j0")
    j1 = parse_bounded_int(get_req(p, "j1", "p"), 1, n - 1, "p.j1")
    pieces = parse_bounded_int(get_req(p, "pieces", "p"), 4, 256, "p.pieces")
    step = parse_bounded_int(get_req(p, "step", "p"), 1, 1000, "p.step")
    unit = parse_bounded_i128(get_req(p, "unit", "p"), Int128(1), Int128(10) ^ 22, "p.unit")
    if mod(unit, Int128(step)) != 0
        fail("unit not divisible by step")
    end
    unit_bi = BigInt(unit)
    n_bi = BigInt(n)

    kappa = parse_rat(get_req(p, "kappa", "p"), "kappa")
    d0 = parse_rat(get_req(p, "d0", "p"), "d0")
    c0_m = parse_rat(get_req(p, "c0_m", "p"), "c0_m")
    lam = parse_rat(get_req(p, "lam", "p"), "lam")
    aux = parse_rat(get_req(p, "aux", "p"), "aux")
    b0_sl = parse_rat(get_req(p, "b0_sl", "p"), "b0_sl")
    b1_sl = parse_rat(get_req(p, "b1_sl", "p"), "b1_sl")
    b2_sl = parse_rat(get_req(p, "b2_sl", "p"), "b2_sl")
    alpha0 = parse_rat(get_req(p, "alpha0", "p"), "alpha0")
    alpha1 = parse_rat(get_req(p, "alpha1", "p"), "alpha1")
    alpha2 = parse_rat(get_req(p, "alpha2", "p"), "alpha2")
    eps_pos = parse_rat(get_req(p, "eps_pos", "p"), "eps_pos")
    eps_neg = parse_rat(get_req(p, "eps_neg", "p"), "eps_neg")
    c0p = parse_rat(get_req(p, "c_chi0_p", "p"), "c_chi0_p")
    c1p = parse_rat(get_req(p, "c_chi1_p", "p"), "c_chi1_p")
    c0m = parse_rat(get_req(p, "c_chi0_m", "p"), "c_chi0_m")
    c1m = parse_rat(get_req(p, "c_chi1_m", "p"), "c_chi1_m")
    delta_H_max = parse_rat(get_req(p, "delta_H_max", "p"), "delta_H_max")
    claimed_ub = parse_rat(get_req(p, "claimed_ub", "p"), "claimed_ub")
    sota_main = parse_rat(get_req(p, "sota_main_ub", "p"), "sota_main_ub")
    sota_pr1055 = parse_rat(get_req(p, "sota_pr1055_ub", "p"), "sota_pr1055_ub")
    sota_pr1106 = parse_rat(get_req(p, "sota_pr1106_ub", "p"), "sota_pr1106_ub")

    if sota_main != parse_rat(get_req(sref, "live_main_sota_ub", "sref"), "sref.main")
        fail("sota_main_ub mismatch")
    end
    if sota_pr1055 != parse_rat(get_req(sref, "live_pr1055_sota_ub", "sref"), "sref.pr1055")
        fail("sota_pr1055_ub mismatch")
    end
    if sota_pr1106 != parse_rat(get_req(sref, "live_pr1106_sota_ub", "sref"), "sref.pr1106")
        fail("sota_pr1106_ub mismatch")
    end
    if lam <= ZQ || lam >= OQ || aux <= lam
        fail("lam/aux ordering invalid")
    end
    if claimed_ub >= sota_main || claimed_ub >= sota_pr1055 || claimed_ub >= sota_pr1106
        fail("claimed_ub does not strictly beat live main, PR #1055, and PR #1106")
    end

    _, ln_inv_hi = atanh_ln_bounds(OQ / lam, 24)
    ln2_lo, _ = atanh_ln_bounds(BigInt(2) // BigInt(1), 24)
    c4c_sq_ub = BigInt(8) * ln_inv_hi / ln2_lo
    if c4c_sq_ub >= claimed_ub * claimed_ub
        fail("8*log_2(1/lam) >= claimed_ub^2")
    end

    q = pieces * step
    L = BigInt(-1) // BigInt(2); R = BigInt(5) // BigInt(6)
    lo = BigInt(-1) // BigInt(3); hi = BigInt(2) // BigInt(3)
    if mod(n, 6) != 0
        fail("n must be divisible by 6")
    end
    a = n_bi // BigInt(4 * j0)
    B = n_bi // BigInt(2 * j1)
    g = B - BigInt(2) * a
    r = BigInt(j0) // n_bi
    beta = B - g
    T = BigInt(q) * B / n_bi
    first = fld(n, 2) + j1
    last = fld(n * 4, 3)
    if last * 3 != 4 * n || !(0 < j0 < j1 && first + q < last)
        fail("grid dimensions invalid")
    end
    knots = RQ[(BigInt(k) * T) / BigInt(pieces) for k in 0:pieces]

    # 1. Geometry, quadratic S-proxy, chord allowance (<3), Phi''(t) < 0
    A_lo = g * r + lo - kappa
    A_hi = g * L + lo + kappa
    if !(alpha2 > ZQ && alpha1 + BigInt(2) * alpha2 * A_hi < ZQ && eps_pos > ZQ && eps_neg > ZQ)
        fail("quadratic S-proxy signs invalid")
    end
    if !(c0p > ZQ && c1p > ZQ && c0m > ZQ && c1m > ZQ)
        fail("chi signs invalid")
    end
    p1 = alpha0 + alpha1 * lo + alpha2 * lo * lo
    p2 = (alpha1 + BigInt(2) * alpha2 * lo) * g
    p3 = alpha2 * g * g
    s_slope_min = alpha1 + BigInt(2) * alpha2 * A_lo

    quad_in_s(c0A::RQ, c1A::RQ, c2A::RQ) = (
        (c0A - c1A / BigInt(3) + c2A / BigInt(9)) / (BigInt(4) * lam),
        (c1A * g - BigInt(2) * c2A * g / BigInt(3)) / (BigInt(4) * lam),
        (c2A * g * g) / (BigInt(4) * lam),
    )
    q0_p, q1_p_pos, q2_p = quad_in_s(b0_sl + kappa * b1_sl / BigInt(3), b1_sl + BigInt(2) * kappa * b2_sl / BigInt(3), b2_sl)
    q0_m, q1_m_pos, q2_m = quad_in_s(b0_sl, b1_sl, b2_sl)
    q1_p_neg = q1_p_pos + kappa * s_slope_min / (BigInt(4) * lam)
    q1_m_neg = q1_m_pos + kappa * s_slope_min / (BigInt(4) * lam)
    if q2_p >= ZQ || q2_m >= ZQ
        fail("Q_+, Q_- must be concave")
    end
    Q_max = max(q0_p + q1_p_neg * A_lo + q2_p * A_lo * A_lo, q0_p + q1_p_neg * A_hi + q2_p * A_hi * A_hi)
    s_vtx = -q1_p_neg / (BigInt(2) * q2_p)
    if A_lo <= s_vtx <= A_hi
        Q_max = max(Q_max, q0_p + q1_p_neg * s_vtx + q2_p * s_vtx * s_vtx)
    end
    c_cub = Q_max / (BigInt(2) * lam)

    if !(BigInt(2) // BigInt(3) < a < BigInt(7) // BigInt(10) &&
         BigInt(-17) // BigInt(100) < g < BigInt(-4) // BigInt(25) &&
         ZQ < T < BigInt(11) // BigInt(1000))
        fail("a, g, T out of range")
    end
    if !(ZQ <= d0 < BigInt(1) // BigInt(32) && c0_m <= ZQ)
        fail("d0, c0_m out of range")
    end
    b_of(tv::RQ)::RQ = B * (OQ - BigInt(3) * tv) - BigInt(6) * d0 * (OQ - tv / T)
    b_t0 = b_of(ZQ); b_tT = b_of(T)
    if !(BigInt(113) // BigInt(100) < b_tT < b_t0 < B < BigInt(6) // BigInt(5) && BigInt(3) * B - BigInt(6) * d0 / T > ZQ)
        fail("b(t) range invalid")
    end
    half_q = BigInt(1) // BigInt(2)
    x_min_mark = min(half_q / B, (half_q - BigInt(4) * d0) / B)
    if !(x_min_mark > BigInt(2) // BigInt(5) && BigInt(2) * c0_m >= -kappa * x_min_mark && abs(BigInt(2) * c0_m) <= kappa)
        fail("marked memory legality failed")
    end
    for te in (ZQ, T)
        dv = d0 * (OQ - te / T); cv = c0_m * (OQ - te / T); bv = b_of(te)
        if !((half_q + T + BigInt(2) * dv) / bv < hi && (half_q + BigInt(2) * dv) / bv <= half_q && BigInt(4) * dv < half_q)
            fail("t_end bounds failed")
        end
        for sig in (1, -2)
            pl = BigInt(sig) * cv
            xsp = (half_q + BigInt(2 * sig) * dv) / bv
            if !(g * lo + BigInt(2) * pl + lo > L && BigInt(-2) * g * xsp + hi - BigInt(4) * pl < R && -g * BigInt(sig) * te / BigInt(2) + pl > BigInt(-1) // BigInt(4))
                fail("marked domain preservation failed")
            end
            if !(A_lo < g * lo + BigInt(2 * sig) * cv + lo < A_hi)
                fail("marked A_lo_t out of [A_lo, A_hi]")
            end
        end
    end
    if !(BigInt(9) // BigInt(25) < r && r == OQ / (BigInt(2) * (B - g)) && r < BigInt(37) // BigInt(100))
        fail("r identity failed")
    end
    if !(kappa < -g / (BigInt(2) * B) && -g / (BigInt(2) * B) + kappa < BigInt(1) // BigInt(12))
        fail("kappa range failed")
    end
    plat = (half_q + T) / B
    if !(plat <= g * r + lo + OQ - kappa && lo + OQ + kappa <= R &&
         plat <= BigInt(-2) * lo - BigInt(2) * kappa &&
         BigInt(-2) * (g * r + lo) + BigInt(2) * kappa <= R &&
         BigInt(-2) * (g * (-kappa / (B - g)) + lo - kappa) <= R)
        fail("plateau cancellation bounds failed")
    end
    x_star = (r - hi) / B
    x_Uj = (OQ / (BigInt(2) * B) - hi) / B
    x_dag = (hi - r) / (BigInt(2) * B)
    i_star = floor_q_int((x_star - L) * n_bi)
    i_Uj = floor_q_int((x_Uj - L) * n_bi)
    i_dag = floor_q_int((x_dag - L) * n_bi)
    if i_star == i_Uj || i_star == i_dag || i_Uj == i_dag
        fail("jump cells not distinct")
    end
    i_lo = floor_q_int((A_lo - L) * n_bi)
    i_hi = ceil_q_int((A_hi - L) * n_bi)
    if !(b2_sl < ZQ && b1_sl + BigInt(2) * b2_sl * (L + BigInt(i_hi) // n_bi) > ZQ)
        fail("M(s) slope envelope concavity/monotonicity failed")
    end
    if c0m - c1m * (OQ + (B + g) / beta) * kappa <= ZQ
        fail("Psi_{chi,-} positivity failed")
    end
    for sv in (L, ZQ, r)
        qp_v = q0_p + (sv < ZQ ? q1_p_neg : q1_p_pos) * sv + q2_p * sv * sv
        qm_v = q0_m + (sv < ZQ ? q1_m_neg : q1_m_pos) * sv + q2_m * sv * sv
        if qp_v <= ZQ || qm_v <= ZQ
            fail("Q_+, Q_- nonpositive")
        end
    end

    lip_lhs = (BigInt(3) // BigInt(2)) * B * B * (BigInt(108) // BigInt(100)) + half_q * beta * B * B * c0p + (BigInt(18) // BigInt(100))
    if lip_lhs >= BigInt(3) // BigInt(1)
        fail("Lip((R_B*W)') >= 3")
    end
    if BigInt(3) // (BigInt(8) * n_bi * n_bi) > (BigInt(3) // BigInt(20)) * (aux - lam)
        fail("smooth cell chord allowance failed")
    end
    if B * delta_H_max / BigInt(2) >= BigInt(20) // BigInt(10^6)
        fail("U_jump >= 20/10^6")
    end
    if BigInt(3) // (BigInt(8) * n_bi * n_bi) + BigInt(20) // (BigInt(4 * 10^6) * n_bi) > (BigInt(2) // BigInt(5)) * (aux - lam)
        fail("U_jump chord allowance failed")
    end
    if BigInt(3) // (BigInt(8) * n_bi * n_bi) + BigInt(1) // (BigInt(4 * 10^6) * n_bi) > (BigInt(3) // BigInt(4)) * (aux - lam)
        fail("x_dagger chord allowance failed")
    end

    b_min = b_tT
    if hi - b_t0 / BigInt(3) - BigInt(2) * d0 <= BigInt(1) // BigInt(4)
        fail("z_lo bound failed")
    end
    bp_abs = BigInt(3) * B - BigInt(6) * d0 / T
    betap = B; betam = B - BigInt(6) * d0 / T
    wb2 = (BigInt(2) // BigInt(3)) * betap * betap + (BigInt(1) // BigInt(3)) * betam * betam
    cb = (BigInt(2) // BigInt(5)) - (-g) * (BigInt(42) // BigInt(100)) / (BigInt(2) * b_min)
    if cb <= BigInt(1) // BigInt(3)
        fail("boundary coeff <= 1/3")
    end
    neg_lb = (BigInt(3) // BigInt(4)) * cb * wb2 / lam
    if (half_q + BigInt(2) * (d0 + abs(c0_m))) / (b_min - g) >= BigInt(2) // BigInt(5)
        fail("x_kink_max >= 2/5")
    end
    dp_abs = d0 / T; cp_abs = abs(c0_m) / T
    kgap = BigInt(6) * (d0 + abs(c0_m)) / (b_min - g)
    tv_ub = (BigInt(3) // BigInt(4)) * ((-g) * bp_abs / b_min) * (BigInt(42) // BigInt(100)) *
            (bp_abs * (BigInt(61) // BigInt(450)) + (BigInt(4) // BigInt(3)) * dp_abs * kgap) / lam
    cb_ub = cp_abs * (abs(betam) + betap) * (BigInt(42) // BigInt(100)) / lam
    if tv_ub + cb_ub + (BigInt(1) // BigInt(20)) + BigInt(2) * lam * bp_abs / BigInt(64) >= neg_lb
        fail("Phi''(t) < 0 concavity check failed")
    end

    # 2. Decode w_ord & validate h_knots (using Int128 safely!)
    w_first = parse_bounded_i128(get_req(cert, "w_ord_first", "cert"), Int128(0), unit, "w_ord_first")
    w_deltas_raw = get_req(cert, "w_ord_deltas", "cert")
    hk_raw = get_req(cert, "h_knots", "cert")
    if !(w_deltas_raw isa Vector) || length(w_deltas_raw) != first
        fail("w_ord_deltas length mismatch")
    end
    if !(hk_raw isa Vector) || length(hk_raw) != pieces + 1
        fail("h_knots length mismatch")
    end
    w_ord = Vector{Int128}(undef, first + 1)
    w_ord[1] = w_first
    cur_w = w_first
    min_w = w_first; max_w = w_first
    for k_i in 1:first
        dv = parse_bounded_i128(w_deltas_raw[k_i], -unit, unit, "w_delta")
        cur_w += dv
        if cur_w < 0 || cur_w > unit
            fail("w_ord outside [0, unit]")
        end
        w_ord[k_i + 1] = cur_w
        if cur_w < min_w; min_w = cur_w; end
        if cur_w > max_w; max_w = cur_w; end
    end
    h_knots = Vector{Int128}(undef, pieces + 1)
    min_h = unit; max_h = Int128(0)
    for k_i in 1:(pieces + 1)
        hv = parse_bounded_i128(hk_raw[k_i], Int128(0), unit, "h_knots")
        h_knots[k_i] = hv
        if hv < min_h; min_h = hv; end
        if hv > max_h; max_h = hv; end
    end
    if min_w * Int128(20) < Int128(3) * unit || max_w > unit
        fail("3/20 <= W <= 1 failed")
    end
    if min_h * Int128(20) < Int128(3) * unit || max_h > unit || h_knots[end] != unit
        fail("3/20 <= H <= 1 failed")
    end
    delta_H = BigInt(h_knots[1] - w_ord[end]) // unit_bi
    if delta_H < ZQ || delta_H > delta_H_max
        fail("0 <= Delta_H <= delta_H_max failed")
    end

    u_cell = Vector{Int128}(undef, last)
    v_cell = Vector{Int128}(undef, last)
    for idx in 1:first
        u_cell[idx] = w_ord[idx]
        v_cell[idx] = w_ord[idx + 1]
    end
    pos = first
    for k_p in 1:pieces
        ha = h_knots[k_p]; hb = h_knots[k_p + 1]
        if mod(hb - ha, Int128(step)) != 0
            fail("h_knots increment not divisible by step")
        end
        inc = fld(hb - ha, Int128(step))
        for k_s in 0:(step - 1)
            pos += 1
            u_cell[pos] = ha + Int128(k_s) * inc
            v_cell[pos] = ha + Int128(k_s + 1) * inc
        end
    end
    if pos >= last
        fail("no plateau cells")
    end
    for idx in (pos + 1):last
        u_cell[idx] = unit
        v_cell[idx] = unit
    end

    max_cell_diff = Int128(0)
    for idx in 1:last
        df = abs(v_cell[idx] - u_cell[idx])
        if df > max_cell_diff; max_cell_diff = df; end
    end
    if BigInt(n) * BigInt(max_cell_diff) * BigInt(100) > BigInt(108) * unit_bi
        fail("cellwise Lip > 108/100")
    end
    min_w_tail = unit
    for idx in (fld(3 * n, 4) + 1):(first + 1)
        if w_ord[idx] < min_w_tail; min_w_tail = w_ord[idx]; end
    end
    if Int128(5) * min_w_tail < Int128(4) * unit || Int128(5) * min_h < Int128(4) * unit
        fail("W, H >= 4/5 on [1/4, 5/6] failed")
    end
    if Int128(5) * w_ord[i_Uj + 1] < Int128(2) * unit || Int128(5) * w_ord[i_Uj + 2] < Int128(2) * unit
        fail("W >= 2/5 on x_{U,jump} cell failed")
    end
    if Int128(4) * w_ord[i_dag + 1] < Int128(3) * unit || Int128(4) * w_ord[i_dag + 2] < Int128(3) * unit
        fail("W >= 3/4 on x_dagger cell failed")
    end

    # 3. Quadratic slope envelope on [A_lo, A_hi]
    if i_hi >= first || i_lo < 0
        fail("[A_lo, A_hi] out of unmarked grid")
    end
    max_w_sl = Int128(0)
    for k_i in i_lo:(i_hi - 1)
        if w_ord[k_i + 2] < w_ord[k_i + 1]
            fail("W' >= 0 failed on [A_lo, A_hi]")
        end
        if w_ord[k_i + 1] > max_w_sl; max_w_sl = w_ord[k_i + 1]; end
        sk = L + BigInt(k_i) // n_bi
        if BigInt(w_ord[k_i + 2] - w_ord[k_i + 1]) * n_bi > (b0_sl + b1_sl * sk + b2_sl * sk * sk) * unit_bi
            fail("quadratic slope envelope failed")
        end
    end
    if w_ord[i_hi + 1] > max_w_sl; max_w_sl = w_ord[i_hi + 1]; end
    if BigInt(max_w_sl) * BigInt(100) > BigInt(42) * unit_bi
        fail("W <= 42/100 on [A_lo, A_hi] failed")
    end

    function eval_W(sv::RQ)::RQ
        z = n_bi * (sv - L)
        idx = floor_q_int(z)
        fr = z - BigInt(idx)
        if idx < 0 || idx >= first
            fail("eval_W out of bounds")
        end
        return (BigInt(w_ord[idx + 1]) + fr * BigInt(w_ord[idx + 2] - w_ord[idx + 1])) / unit_bi
    end

    eval_S(sv::RQ)::RQ = (eval_W(g * sv + lo) + kappa * sv * (p1 + p2 * sv + p3 * sv * sv)) / (BigInt(2) * lam)

    # 4. Quadratic S-proxy residual with exact cubic sag
    ylo = g * A_hi + lo; yhi = g * A_lo + lo
    ks0 = ceil_q_int((ylo - L) * n_bi); ks1 = floor_q_int((yhi - L) * n_bi)
    M_d2 = BigInt(2) * abs(kappa * p2 / (BigInt(2) * lam) - alpha2) +
           BigInt(6) * abs(kappa * p3 / (BigInt(2) * lam)) * max(abs(A_lo), abs(A_hi))
    sag_S = M_d2 / (BigInt(8) * (abs(g) * n_bi) ^ 2)
    max_S_diff = max(abs(eval_S(A_lo) - (alpha0 + alpha1 * A_lo + alpha2 * A_lo * A_lo)),
                     abs(eval_S(A_hi) - (alpha0 + alpha1 * A_hi + alpha2 * A_hi * A_hi)))
    for k_i in ks0:ks1
        sv = (L + (BigInt(k_i) // n_bi) - lo) / g
        df = abs(eval_S(sv) - (alpha0 + alpha1 * sv + alpha2 * sv * sv))
        if df > max_S_diff; max_S_diff = df; end
    end
    res_S = max_S_diff + sag_S
    ep_need = res_S / (BigInt(2) * lam)
    en_need = (res_S + max(eps_pos, eps_neg) * kappa * abs(A_lo) + c_cub * kappa * kappa * A_lo * A_lo) / (BigInt(2) * lam)
    if ep_need > eps_pos || en_need > eps_neg
        fail("quadratic S-proxy eps_pos/eps_neg bound failed")
    end

    # 5. Signed linear-density chi bounds
    A_r = g * r + lo
    W_r = eval_W(A_r)
    kr0 = floor_q_int((A_r - kappa - L) * n_bi)
    krm = floor_q_int((A_r - L) * n_bi)
    kr1 = ceil_q_int((A_r + kappa - L) * n_bi)
    Mp_max = ZQ
    for k_i in krm:(kr1 - 1)
        sl = (BigInt(w_ord[k_i + 2] - w_ord[k_i + 1]) * n_bi) // unit_bi
        if sl > Mp_max; Mp_max = sl; end
    end
    mm_min = BigInt(100) // BigInt(1)
    for k_i in kr0:krm
        sl = (BigInt(w_ord[k_i + 2] - w_ord[k_i + 1]) * n_bi) // unit_bi
        if sl < mm_min; mm_min = sl; end
    end
    yc0 = g * (A_r + kappa) + lo; yc1 = g * (A_r - kappa) + lo
    kc0 = ceil_q_int((yc0 - L) * n_bi); kc1 = floor_q_int((yc1 - L) * n_bi)
    sag_S_chi = (BigInt(2) * abs(p2) + BigInt(6) * abs(p3) * max(abs(A_r - kappa), abs(A_r + kappa))) * kappa /
                (BigInt(16) * lam * (abs(g) * n_bi) ^ 2)
    S_chi_max = max(eval_S(A_r - kappa), eval_S(A_r + kappa))
    for k_i in kc0:kc1
        uv = (L + (BigInt(k_i) // n_bi) - lo) / g
        sv = eval_S(uv)
        if sv > S_chi_max; S_chi_max = sv; end
    end
    S_chi_max += sag_S_chi
    if (W_r + kappa * (r + kappa / beta) * S_chi_max) / (BigInt(2) * lam) > c0p
        fail("c_chi0_p bound failed")
    end
    if Mp_max / (BigInt(4) * lam) > c1p
        fail("c_chi1_p bound failed")
    end
    if (W_r + kappa * r * S_chi_max) / (BigInt(2) * lam) > c0m
        fail("c_chi0_m bound failed")
    end
    if c1m > mm_min / (BigInt(4) * lam)
        fail("c_chi1_m lower-slope bound failed")
    end

    # 6. x_* jump elimination, x_dagger jump <= 1e-6, H' <= 1/64
    S_r = eval_S(r)
    Q_p_r = q0_p + q1_p_pos * r + q2_p * r * r
    if c0p < S_r + eps_pos * kappa * r || c1p < Q_p_r
        fail("x_* jump elimination failed")
    end
    h_dag = BigInt(2) * kappa * x_dag
    dag_jump = (B / BigInt(2)) * ((c0p - S_r) * h_dag + (c1p - Q_p_r) * h_dag * h_dag)
    if dag_jump > BigInt(1) // BigInt(10^6)
        fail("x_dagger jump > 1/10^6")
    end
    step_T = T / BigInt(pieces)
    for k_p in 1:pieces
        sl = (BigInt(h_knots[k_p + 1] - h_knots[k_p]) // unit_bi) / step_T
        if sl > BigInt(1) // BigInt(64)
            fail("H' > 1/64")
        end
    end

    # 7. Exact cumulative primitives (Int128 for s1/s2/s3: max s3 ~ 8e32 << 1.7e38; use BigInt for zero overflow risk!)
    s1 = Vector{BigInt}(undef, last + 1)
    s2 = Vector{BigInt}(undef, last + 1)
    s3 = Vector{BigInt}(undef, last + 1)
    s1[1] = BigInt(0); s2[1] = BigInt(0); s3[1] = BigInt(0)
    for idx in 1:last
        ui = BigInt(u_cell[idx]); vi = BigInt(v_cell[idx])
        s3[idx + 1] = s3[idx] + BigInt(4) * s2[idx] + BigInt(6) * s1[idx] + BigInt(3) * ui + vi
        s2[idx + 1] = s2[idx] + BigInt(3) * s1[idx] + BigInt(2) * ui + vi
        s1[idx + 1] = s1[idx] + ui + vi
    end

    d_p1 = BigInt(2) * n_bi * unit_bi
    d_p2 = BigInt(6) * n_bi * n_bi * unit_bi
    d_p3 = BigInt(24) * n_bi * n_bi * n_bi * unit_bi

    function at(xv::RQ)::NTuple{3, RQ}
        z = n_bi * (xv - L)
        idx = floor_q_int(z)
        tf = z - BigInt(idx)
        if idx == last && tf == ZQ
            return (s1[last + 1] // d_p1, s2[last + 1] // d_p2, s3[last + 1] // d_p3)
        end
        if idx < 0 || idx >= last
            fail("primitive index out of bounds")
        end
        ui = BigInt(u_cell[idx + 1])
        di = BigInt(v_cell[idx + 1] - u_cell[idx + 1])
        tf2 = tf * tf; tf3 = tf2 * tf; tf4 = tf3 * tf
        pv = s1[idx + 1] + BigInt(2) * ui * tf + di * tf2
        hv = s2[idx + 1] + BigInt(3) * s1[idx + 1] * tf + BigInt(3) * ui * tf2 + di * tf3
        jv = s3[idx + 1] + BigInt(4) * s2[idx + 1] * tf + BigInt(6) * s1[idx + 1] * tf2 + BigInt(4) * ui * tf3 + di * tf4
        return (pv / d_p1, hv / d_p2, jv / d_p3)
    end

    function edges_sigma(xv::RQ, bv::RQ, dv::RQ, cv::RQ, sig::Int)::NTuple{5, RQ}
        ze = bv * xv - BigInt(2 * sig) * dv
        sh = (bv - g) * xv - BigInt(2 * sig) * (dv + cv)
        Av = max(g * xv + BigInt(2 * sig) * cv, ze - half_q) + lo
        Uv = Av + OQ + min(ZQ, sh)
        Dv = BigInt(-2) * Av
        Ev = Dv - BigInt(2) * min(half_q, max(ZQ, sh))
        if !(L < Av && Av < Uv && Uv < R && L < Ev && Ev <= Dv && Dv < R)
            fail("edges outside I")
        end
        return (Av, Uv, Dv, Ev, sh)
    end

    function chi_pos(ai::RQ, bi::RQ, h::RQ)::RQ
        if h <= ZQ; return ZQ; end
        v_ = max(ZQ, min(h / beta, ai - r))
        w_ = max(ZQ, min(h / beta, bi - r))
        if w_ <= v_; return ZQ; end
        k0 = c0p * h + c1p * h * h
        k1 = -c0p * beta + c1p * (BigInt(2) * g) * h
        k2 = -c1p * (B + g) * beta
        return k0 * (w_ - v_) + k1 * (w_ * w_ - v_ * v_) / BigInt(2) + k2 * (w_ ^ 3 - v_ ^ 3) / BigInt(3)
    end

    function chi_neg(ai::RQ, bi::RQ, ta::RQ)::RQ
        if ta <= ZQ; return ZQ; end
        v_ = max(ZQ, min(ta / beta, r - bi))
        w_ = max(ZQ, min(ta / beta, r - ai))
        if w_ <= v_; return ZQ; end
        k0 = c0m * ta - c1m * ta * ta
        k1 = -c0m * beta - c1m * (BigInt(2) * g) * ta
        k2 = c1m * (B + g) * beta
        return k0 * (w_ - v_) + k1 * (w_ * w_ - v_ * v_) / BigInt(2) + k2 * (w_ ^ 3 - v_ ^ 3) / BigInt(3)
    end

    function avg_prim(xv::RQ, yv::RQ)::RQ
        px, hx, _ = at(xv)
        return xv == yv ? px : (at(yv)[2] - hx) / (yv - xv)
    end

    function pmom(xv::RQ, yv::RQ, px::RQ, py::RQ, pw::Int, deg::Int)::RQ
        m_ = (py - px) / (yv - xv)
        c_ = px - m_ * xv
        if deg == 1
            return m_ * (yv ^ (pw + 2) - xv ^ (pw + 2)) / BigInt(pw + 2) + c_ * (yv ^ (pw + 1) - xv ^ (pw + 1)) / BigInt(pw + 1)
        elseif deg == 2
            return m_ * m_ * (yv ^ (pw + 3) - xv ^ (pw + 3)) / BigInt(pw + 3) +
                   BigInt(2) * m_ * c_ * (yv ^ (pw + 2) - xv ^ (pw + 2)) / BigInt(pw + 2) +
                   c_ * c_ * (yv ^ (pw + 1) - xv ^ (pw + 1)) / BigInt(pw + 1)
        elseif deg == 3
            return (m_ ^ 3) * (yv ^ (pw + 4) - xv ^ (pw + 4)) / BigInt(pw + 4) +
                   BigInt(3) * m_ * m_ * c_ * (yv ^ (pw + 3) - xv ^ (pw + 3)) / BigInt(pw + 3) +
                   BigInt(3) * m_ * c_ * c_ * (yv ^ (pw + 2) - xv ^ (pw + 2)) / BigInt(pw + 2) +
                   (c_ ^ 3) * (yv ^ (pw + 1) - xv ^ (pw + 1)) / BigInt(pw + 1)
        elseif deg == 4
            return (m_ ^ 4) * (yv ^ (pw + 5) - xv ^ (pw + 5)) / BigInt(pw + 5) +
                   BigInt(4) * (m_ ^ 3) * c_ * (yv ^ (pw + 4) - xv ^ (pw + 4)) / BigInt(pw + 4) +
                   BigInt(6) * m_ * m_ * c_ * c_ * (yv ^ (pw + 3) - xv ^ (pw + 3)) / BigInt(pw + 3) +
                   BigInt(4) * m_ * (c_ ^ 3) * (yv ^ (pw + 2) - xv ^ (pw + 2)) / BigInt(pw + 2) +
                   (c_ ^ 4) * (yv ^ (pw + 1) - xv ^ (pw + 1)) / BigInt(pw + 1)
        else
            fail("unsupported pmom degree")
        end
    end

    function boole_deg5(fn::Function, xv::RQ, yv::RQ)::RQ
        h_ = (yv - xv) / BigInt(4)
        return (yv - xv) * (BigInt(7) * fn(xv) + BigInt(32) * fn(xv + h_) + BigInt(12) * fn(xv + BigInt(2) * h_) +
                            BigInt(32) * fn(xv + BigInt(3) * h_) + BigInt(7) * fn(yv)) / BigInt(90)
    end

    sum_hk = BigInt(0)
    for k_p in 1:pieces
        sum_hk += BigInt(h_knots[k_p]) + BigInt(h_knots[k_p + 1])
    end
    area_H = (sum_hk * T) / (BigInt(2 * pieces) * unit_bi)

    function corr_sub(xv::RQ, yv::RQ, bv::RQ, dv::RQ, cv::RQ, sig::Int)::RQ
        mid = (xv + yv) / BigInt(2)
        Ax, Ux, _, Ex, _ = edges_sigma(xv, bv, dv, cv, sig)
        Ay, Uy, _, Ey, _ = edges_sigma(yv, bv, dv, cv, sig)
        _, _, _, _, shm = edges_sigma(mid, bv, dv, cv, sig)
        hh = shm > ZQ; xp = mid > ZQ
        tpx = min(r, Ux); tpy = min(r, Uy)
        E0x = min(r, Ex); E0y = min(r, Ey)
        if !(Ax < ZQ && Ay < ZQ && tpx > ZQ && tpy > ZQ)
            fail("low branch straddle check failed")
        end
        if !((xv >= ZQ && yv >= ZQ) || (xv <= ZQ && yv <= ZQ))
            fail("x sign constancy failed")
        end
        if hh && !((E0x >= ZQ && E0y >= ZQ) || (E0x <= ZQ && E0y <= ZQ))
            fail("E0 sign constancy failed")
        end
        d2 = (yv * yv - xv * xv) / BigInt(2)
        d3 = (yv ^ 3 - xv ^ 3) / BigInt(3)

        function momF(px::RQ, py::RQ)::RQ
            m_ = (py - px) / (yv - xv)
            v_ = g * px + lo
            if m_ != ZQ
                _, hx, jx = at(v_)
                _, hy, jy = at(g * py + lo)
                ssl = g * m_
                mass = (yv * hy - xv * hx) / ssl - (jy - jx) / (ssl * ssl)
            else
                mass = d2 * at(v_)[1]
            end
            return (mass / g + kappa * (p1 * pmom(xv, yv, px, py, 1, 2) / BigInt(2) +
                                        p2 * pmom(xv, yv, px, py, 1, 3) / BigInt(3) +
                                        p3 * pmom(xv, yv, px, py, 1, 4) / BigInt(4))) / (BigInt(2) * lam)
        end

        lin_int = kappa * (momF(tpx, tpy) - momF(Ax, Ay) - momF(r, r) + momF(E0x, E0y)) / BigInt(2)
        if xp
            q0l, q1nl, q1pl, q2l = q0_m, q1_m_neg, q1_m_pos, q2_m
            q0h, q1nh, q1ph, q2h = q0_p, q1_p_neg, q1_p_pos, q2_p
        else
            q0l, q1nl, q1pl, q2l = q0_p, q1_p_neg, q1_p_pos, q2_p
            q0h, q1nh, q1ph, q2h = q0_m, q1_m_neg, q1_m_pos, q2_m
        end
        lQi = q0l * (pmom(xv, yv, tpx, tpy, 2, 1) - pmom(xv, yv, Ax, Ay, 2, 1)) -
              (q1nl / BigInt(2)) * pmom(xv, yv, Ax, Ay, 2, 2) +
              (q1pl / BigInt(2)) * pmom(xv, yv, tpx, tpy, 2, 2) +
              (q2l / BigInt(3)) * (pmom(xv, yv, tpx, tpy, 2, 3) - pmom(xv, yv, Ax, Ay, 2, 3))
        hQi = ZQ
        if hh
            if E0x >= ZQ && E0y >= ZQ
                hQi = q0h * (r * d3 - pmom(xv, yv, E0x, E0y, 2, 1)) +
                      (q1ph / BigInt(2)) * (r * r * d3 - pmom(xv, yv, E0x, E0y, 2, 2)) +
                      (q2h / BigInt(3)) * (r ^ 3 * d3 - pmom(xv, yv, E0x, E0y, 2, 3))
            else
                hQi = q0h * (r * d3 - pmom(xv, yv, E0x, E0y, 2, 1)) -
                      (q1nh / BigInt(2)) * pmom(xv, yv, E0x, E0y, 2, 2) +
                      (q1ph / BigInt(2)) * r * r * d3 +
                      (q2h / BigInt(3)) * (r ^ 3 * d3 - pmom(xv, yv, E0x, E0y, 2, 3))
            end
        end
        qtot = kappa * kappa * (lQi / BigInt(2) + hQi)

        function chat(xt::RQ)::RQ
            At, Ut, Dt, Et, sht = edges_sigma(xt, bv, dv, cv, sig)
            if xt <= ZQ
                return chi_pos(At, Ut, -kappa * xt) / BigInt(2) + (sht > ZQ ? chi_neg(Et, Dt, BigInt(-2) * kappa * xt) / BigInt(4) : ZQ)
            end
            return chi_neg(At, Ut, kappa * xt) / BigInt(2) + (sht > ZQ ? chi_pos(Et, Dt, BigInt(2) * kappa * xt) / BigInt(4) : ZQ)
        end
        ctot = boole_deg5(chat, xv, yv)
        sgx = xp ? OQ : -OQ
        el = xp ? eps_neg : eps_pos
        eh = xp ? eps_pos : eps_neg
        la = sgx * (pmom(xv, yv, Ax, Ay, 1, 2) + pmom(xv, yv, tpx, tpy, 1, 2)) / BigInt(2)
        ha_ = ZQ
        if hh
            if E0x >= ZQ && E0y >= ZQ
                ha_ = sgx * (r * r * d2 - pmom(xv, yv, E0x, E0y, 1, 2)) / BigInt(2)
            else
                ha_ = sgx * (r * r * d2 + pmom(xv, yv, E0x, E0y, 1, 2)) / BigInt(2)
            end
        end
        mtot = kappa * kappa * (el * la / BigInt(2) + eh * ha_ / BigInt(2))
        cbt = ZQ
        if xp
            cbt += c_cub * (kappa ^ 3) * (pmom(xv, yv, tpx, tpy, 1, 3) - pmom(xv, yv, Ax, Ay, 1, 3)) / BigInt(6)
        end
        if hh && !xp
            cbt += c_cub * (kappa ^ 3) * (-(r ^ 3 * d2 - pmom(xv, yv, E0x, E0y, 1, 3))) / BigInt(6)
        end
        return lin_int - qtot - ctot - mtot - cbt
    end

    vals_lam = Vector{RQ}(undef, pieces + 1)
    for ki in 1:(pieces + 1)
        tv = knots[ki]
        dv = d0 * (OQ - tv / T); cv = c0_m * (OQ - tv / T); bv = b_of(tv)
        gc = ZQ
        for (sig, wt) in ((1, BigInt(2) // BigInt(3)), (-2, BigInt(1) // BigInt(3)))
            xsp = (half_q + BigInt(2 * sig) * dv) / bv
            x0 = BigInt(2 * sig) * (dv + cv) / (bv - g)
            xk = (half_q + BigInt(2 * sig) * (dv + cv)) / (bv - g)
            xUr = (r - hi + BigInt(2 * sig) * dv) / bv
            xUrp = (r - hi + BigInt(2 * sig) * dv) / (bv + kappa / beta)
            xEr = (hi - r + BigInt(4 * sig) * dv) / (BigInt(2) * bv)
            xErp = (hi - r + BigInt(4 * sig) * dv) / (BigInt(2) * (bv + kappa / beta))
            xE0 = (hi + BigInt(4 * sig) * dv) / (BigInt(2) * bv)
            pts_k = RQ[lo, xsp]
            for pt in (xUr, xUrp, ZQ, x0, xErp, xEr, xE0, xk)
                if lo < pt && pt < xsp
                    push!(pts_k, pt)
                end
            end
            pts_k = sort(unique(pts_k))
            mass = hi + (area_H - half_q - BigInt(2 * sig) * dv - T) / bv
            for idx_p in 1:(length(pts_k) - 1)
                xa = pts_k[idx_p]; xb = pts_k[idx_p + 1]
                Ax, Ux, Dx, Ex, _ = edges_sigma(xa, bv, dv, cv, sig)
                Ay, Uy, Dy, Ey, _ = edges_sigma(xb, bv, dv, cv, sig)
                bi = (xb - xa) * (BigInt(2) * (avg_prim(Ux, Uy) - avg_prim(Ax, Ay)) + avg_prim(Dx, Dy) - avg_prim(Ex, Ey)) / BigInt(4)
                mass += (bi + corr_sub(xa, xb, bv, dv, cv, sig)) / lam
            end
            gc += wt * mass
        end
        vals_lam[ki] = (BigInt(3) // BigInt(4)) * gc
    end

    for ki in 1:(pieces + 1)
        if vals_lam[ki] * unit_bi < lam * BigInt(h_knots[ki])
            fail("mark knot inequality G_hat(t_k) >= lam * H(t_k) failed")
        end
    end
    g_T = vals_lam[end]

    # 8. Exact streaming ordinary fixed-point check on ALL 135,829 grid nodes
    den = lcm(BigInt(3), lcm(denominator(B), denominator(g)))
    den2 = den * den
    den4 = den2 * den2

    function loc(xv::RQ, d_scale::BigInt)::Tuple{Int, BigInt}
        tv = n_bi * (xv - L) * d_scale
        if denominator(tv) != BigInt(1)
            fail("non-exact grid locate")
        end
        q_i, r_i = fldmod(numerator(tv), d_scale)
        return (parse_bounded_int(q_i, 0, last, "loc.idx"), r_i)
    end

    function pval(idx::Int, ti::BigInt, di::BigInt)::BigInt
        if idx == last && ti == BigInt(0)
            return di * di * s1[last + 1]
        end
        ui = BigInt(u_cell[idx + 1])
        return di * di * s1[idx + 1] + BigInt(2) * di * ti * ui + ti * ti * BigInt(v_cell[idx + 1] - u_cell[idx + 1])
    end

    function qint_quad(u_v::RQ, ut::RQ, q0::RQ, q1n::RQ, q1p::RQ, q2::RQ)::RQ
        nl = min(u_v, ZQ); nh = min(ut, ZQ); pl = max(u_v, ZQ); ph = max(ut, ZQ)
        return q0 * (ut - u_v) + q1n * (nh * nh - nl * nl) / BigInt(2) +
               q1p * (ph * ph - pl * pl) / BigInt(2) + q2 * (ut ^ 3 - u_v ^ 3) / BigInt(3)
    end

    function abs_int(u_v::RQ, ut::RQ)::RQ
        fa_u = u_v >= ZQ ? (u_v * u_v / BigInt(2)) : -(u_v * u_v / BigInt(2))
        fa_t = ut >= ZQ ? (ut * ut / BigInt(2)) : -(ut * ut / BigInt(2))
        return fa_t - fa_u
    end

    c0_row = OQ / (BigInt(8) * n_bi * den2 * aux)
    c1_base = kappa / (BigInt(8) * lam * g * n_bi * den4 * aux)
    unit_over_aux = (unit_bi // BigInt(1)) / aux
    kap2 = kappa * kappa; kap3 = kap2 * kappa

    for i in 0:first
        xv = L + (BigInt(i) // n_bi)
        Av, Uv, Dv, Ev, _ = edges_sigma(xv, B, ZQ, ZQ, 1)
        bA = loc(Av, den); bU = loc(Uv, den); bD = loc(Dv, den); bE = loc(Ev, den)
        tp = min(r, Uv); E0 = min(r, Ev)
        i_tp = loc(g * tp + lo, den2); i_A = loc(g * Av + lo, den2)
        i_r = loc(g * r + lo, den2); i_E0 = loc(g * E0 + lo, den2)
        pF = p1 * (tp * tp - Av * Av - r * r + E0 * E0) / BigInt(2) +
             p2 * (tp ^ 3 - Av ^ 3 - r ^ 3 + E0 ^ 3) / BigInt(3) +
             p3 * (tp ^ 4 - Av ^ 4 - r ^ 4 + E0 ^ 4) / BigInt(4)
        if xv <= ZQ
            lQ = qint_quad(Av, tp, q0_p, q1_p_neg, q1_p_pos, q2_p)
            hQ = ZQ
            ch = chi_pos(Av, Uv, -kappa * xv) / BigInt(2)
            mx = eps_pos * abs_int(Av, tp) * kap2 * (-xv) / BigInt(2)
            cb_t = ZQ
        else
            lQ = qint_quad(Av, tp, q0_m, q1_m_neg, q1_m_pos, q2_m)
            hQ = qint_quad(E0, r, q0_p, q1_p_neg, q1_p_pos, q2_p)
            ch = chi_neg(Av, Uv, kappa * xv) / BigInt(2) + chi_pos(Ev, Dv, BigInt(2) * kappa * xv) / BigInt(4)
            mx = (eps_neg * abs_int(Av, tp) + eps_pos * abs_int(E0, r)) * kap2 * xv / BigInt(2)
            cb_t = c_cub * (tp ^ 3 - Av ^ 3) / BigInt(3) * kap3 * xv / BigInt(2)
        end
        c1_row = c1_base * xv
        c2_row = unit_over_aux * (kap2 * xv * pF / (BigInt(4) * lam) - (lQ / BigInt(2) + hQ) * kap2 * xv * xv - ch - mx - cb_t)
        base_sum = BigInt(2) * (pval(bU[1], bU[2], den) - pval(bA[1], bA[2], den)) + pval(bD[1], bD[2], den) - pval(bE[1], bE[2], den)
        in_sum = pval(i_tp[1], i_tp[2], den2) - pval(i_A[1], i_A[2], den2) - pval(i_r[1], i_r[2], den2) + pval(i_E0[1], i_E0[2], den2)
        lhs_q = c0_row * base_sum + c1_row * in_sum + c2_row
        if lhs_q < BigInt(w_ord[i + 1]) // BigInt(1)
            fail("ordinary fixed-point R_B^* W >= aux*W failed")
        end
    end

    dw = get_req(cert, "derived_witness", "cert")
    if parse_bounded_int(get_req(dw, "ordinary_grid_nodes", "dw"), 1, 2000000, "dw.nodes") != length(w_ord)
        fail("derived_witness.ordinary_grid_nodes mismatch")
    end
    if parse_bounded_int(get_req(dw, "mark_knots", "dw"), 1, 500, "dw.knots") != length(h_knots)
        fail("derived_witness.mark_knots mismatch")
    end
    if parse_bounded_int(get_req(dw, "slope_envelope_cells", "dw"), 1, 500000, "dw.slcells") != (i_hi - i_lo)
        fail("derived_witness.slope_envelope_cells mismatch")
    end
    if parse_rat(get_req(dw, "strict_gain_vs_main", "dw"), "dw.gain_main") != sota_main - claimed_ub
        fail("derived_witness.strict_gain_vs_main mismatch")
    end
    if parse_rat(get_req(dw, "strict_gain_vs_pr1055", "dw"), "dw.gain_pr1055") != sota_pr1055 - claimed_ub
        fail("derived_witness.strict_gain_vs_pr1055 mismatch")
    end
    if parse_rat(get_req(dw, "strict_gain_vs_pr1106", "dw"), "dw.gain_pr1106") != sota_pr1106 - claimed_ub
        fail("derived_witness.strict_gain_vs_pr1106 mismatch")
    end

    return (
        sota_sha = sref_sha,
        n = n,
        nodes = length(w_ord),
        knots = length(h_knots),
        lam = lam,
        g_T = g_T,
        delta_H = delta_H,
        res_S = res_S,
        claimed_ub = claimed_ub,
        sota_main = sota_main,
        sota_pr1055 = sota_pr1055,
        sota_pr1106 = sota_pr1106,
        gain_main = sota_main - claimed_ub,
        gain_pr1055 = sota_pr1055 - claimed_ub,
        gain_pr1106 = sota_pr1106 - claimed_ub,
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

function shallow_clone(cert::Dict{String, Any})::Dict{String, Any}
    c = copy(cert)
    c["parameters"] = copy(cert["parameters"])
    c["sota_reference"] = copy(cert["sota_reference"])
    c["derived_witness"] = copy(cert["derived_witness"])
    return c
end

function run_negative_controls(base_cert::Dict{String, Any})::Int
    expect_reject("NC-01_float_literal", () -> strict_json_loads_str("{\"x\": 2.50533}"))
    expect_reject("NC-02_sci_notation", () -> strict_json_loads_str("{\"x\": 1e-10}"))
    expect_reject("NC-03_nan_token", () -> strict_json_loads_str("{\"x\": NaN}"))
    expect_reject("NC-04_nested_dup_key", () -> strict_json_loads_str("{\"a\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC-05_invalid_unicode", () -> strict_json_loads_str("{\"s\": \"\\uZZZZ\"}"))
    expect_reject("NC-06_lone_surrogate", () -> strict_json_loads_str("{\"s\": \"\\uD800\"}"))
    expect_reject("NC-07_non_ascii_digit", () -> parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", () -> parse_rat("\u00b2/3", "nc08"))

    c = shallow_clone(base_cert); c["unconditional"] = false
    expect_reject("NC-09_forged_unconditional_false", () -> verify_cert_obj(c))

    c = shallow_clone(base_cert); c["sota_reference"]["live_pr1055_sota_ub"] = "2/1"
    expect_reject("NC-10_forged_sota_pin", () -> verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["aux"] = "58051844989/100000000000"
    expect_reject("NC-11_chord_allowance_fail", () -> verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["delta_H_max"] = "1/100000"
    expect_reject("NC-12_delta_H_exceeded", () -> verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["b0_sl"] = "1/1"
    expect_reject("NC-13_slope_envelope_fail", () -> verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["eps_pos"] = "1/10000000"
    expect_reject("NC-14_quad_S_proxy_fail", () -> verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["c_chi0_p"] = "1/5"
    expect_reject("NC-15_chi_bound_fail", () -> verify_cert_obj(c))

    c = shallow_clone(base_cert); c["h_knots"] = copy(base_cert["h_knots"]); c["h_knots"][1] = c["h_knots"][1] + BigInt(74) * (BigInt(10) ^ 11)
    expect_reject("NC-16_tampered_mark_knot", () -> verify_cert_obj(c))

    c = shallow_clone(base_cert); c["w_ord_first"] = base_cert["w_ord_first"] + BigInt(10) ^ 12
    c["w_ord_deltas"] = copy(base_cert["w_ord_deltas"]); c["w_ord_deltas"][1] = c["w_ord_deltas"][1] - BigInt(10) ^ 12
    expect_reject("NC-17_tampered_ordinary_node", () -> verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["claimed_ub"] = "25053321940/10000000000"
    expect_reject("NC-18_unjustified_ub", () -> verify_cert_obj(c))

    c = shallow_clone(base_cert); c["derived_witness"]["ordinary_grid_nodes"] = BigInt(10) ^ 40
    expect_reject("NC-19_huge_int_bounds", () -> verify_cert_obj(c))

    c = shallow_clone(base_cert); c["parameters"]["eps_neg"] = "2/1000000"
    expect_reject("NC-20_donahue_kappa2_eps_neg_too_small", () -> verify_cert_obj(c))

    return 20
end

function main()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c4c_ub_cert.json")
    try
        sha256_self_test()
        raw_bytes = read(cert_path)
        cert_sha = sha256_hex(raw_bytes)
        cert = strict_json_loads(raw_bytes)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert)

        println("C_4c UB INDEPENDENT VERIFICATION")
        println("CERT_SHA256: ", cert_sha)
        println("SOTA_PIN_SHA256: ", res.sota_sha)
        println("UNCONDITIONAL: true")
        println("GRID: n=", res.n, " ordinary_nodes=", res.nodes, " mark_knots=", res.knots)
        println("LAM_EXACT: ", numerator(res.lam), "/", denominator(res.lam))
        println("G_HAT_T_DEC12: ", format_decimal_trunc(res.g_T, 12))
        println("DELTA_H_DEC10: ", format_decimal_trunc(res.delta_H, 10))
        println("RES_S_QUAD_DEC10: ", format_decimal_trunc(res.res_S, 10))
        println("CLAIMED_UB: ", numerator(res.claimed_ub), "/", denominator(res.claimed_ub))
        println("CLAIMED_UB_DEC12: ", format_decimal_trunc(res.claimed_ub, 12))
        println("SOTA_MAIN_UB: ", numerator(res.sota_main), "/", denominator(res.sota_main))
        println("SOTA_PR1055_UB: ", numerator(res.sota_pr1055), "/", denominator(res.sota_pr1055))
        println("SOTA_PR1106_UB: ", numerator(res.sota_pr1106), "/", denominator(res.sota_pr1106))
        println("GAIN_VS_MAIN: ", numerator(res.gain_main), "/", denominator(res.gain_main))
        println("GAIN_VS_PR1055: ", numerator(res.gain_pr1055), "/", denominator(res.gain_pr1055))
        println("GAIN_VS_PR1106: ", numerator(res.gain_pr1106), "/", denominator(res.gain_pr1106))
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
