#!/usr/bin/env julia
# Independent zero-float verifier (Engine 2: pure Base Julia, 0 using/import) for WR #78 (C_88b UB).
# Certifies C_88b <= 3807235707/1000000000 = 3.807235707 < 3.80723573 (PR #1098) < 3.8075 ([Sta25], Adv. Math. 2025).
# Zero floats, zero BigFloat, zero setrounding, zero @assert, zero using/import.
# Every Int(...) narrowing cast is guarded by parse_bounded_int!

const MAX_JSON_DEPTH = 64
const MAX_INT_DIGITS = 2000
const MAX_RAT_LEN = 4096
const PINNED_THEOREMS_SHA256 = "6b4fe8af905045c3ce5467e426356d77f5a07a015ccc7cc06f061e2882bba6ca"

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
        num_s = SubString(num_s, 2) |> String
        if num_s == "0"
            fail(label * ": negative zero forbidden")
        end
    end
    num = parse_strict_uint_str(num_s, label * ".num", true)
    den = parse_strict_uint_str(den_s, label * ".den", false)
    if neg
        num = -num
    end
    r = num // den
    if numerator(r) != num || denominator(r) != den
        fail(label * ": rational string must be in lowest terms")
    end
    return r
end

function require_dict(val, label::String)::Dict{String, Any}
    if !(val isa Dict{String, Any})
        fail(label * ": expected JSON object")
    end
    return val
end

function require_list(val, label::String)::Vector{Any}
    if !(val isa Vector{Any})
        fail(label * ": expected JSON array")
    end
    return val
end

function require_str(val, label::String)::String
    if !(val isa String)
        fail(label * ": expected JSON string")
    end
    return val
end

function require_bool(val, label::String)::Bool
    if !(val isa Bool)
        fail(label * ": expected JSON boolean")
    end
    return val
end

function get_req(d::Dict{String, Any}, key::String, label::String)
    if !haskey(d, key)
        fail(label * ": missing key " * key)
    end
    return d[key]
end

function exact_det4(mat::Vector{Vector{Rational{BigInt}}})::Rational{BigInt}
    m = [copy(mat[r]) for r in 1:4]
    det = BigInt(1) // BigInt(1)
    for col in 1:4
        piv = 0
        for r in col:4
            if m[r][col] != 0
                piv = r
                break
            end
        end
        if piv == 0
            return BigInt(0) // BigInt(1)
        end
        if piv != col
            tmp = m[col]; m[col] = m[piv]; m[piv] = tmp
            det = -det
        end
        pv = m[col][col]
        det *= pv
        for r in (col + 1):4
            if m[r][col] != 0
                fac = m[r][col] // pv
                for c in col:4
                    m[r][c] -= fac * m[col][c]
                end
            end
        end
    end
    return det
end

function enumerate_5_permutations()::Vector{NTuple{5, Int}}
    res = NTuple{5, Int}[]
    used = falses(5)
    cur = zeros(Int, 5)
    function bt(depth::Int)
        if depth > 5
            push!(res, (cur[1], cur[2], cur[3], cur[4], cur[5]))
            return
        end
        for x in 1:5
            if !used[x]
                used[x] = true
                cur[depth] = x
                bt(depth + 1)
                used[x] = false
            end
        end
    end
    bt(1)
    return res
end

function format_decimal_trunc(f::Rational{BigInt}, digits::Int)::String
    if f < 0
        fail("format_decimal_trunc expects nonnegative rational")
    end
    scale = BigInt(10) ^ digits
    scaled = div(numerator(f) * scale, denominator(f))
    int_part = div(scaled, scale)
    frac_part = mod(scaled, scale)
    frac_str = lpad(string(frac_part), digits, '0')
    return string(int_part) * "." * frac_str
end

function verify_cert_obj(cert)
    root = require_dict(cert, "root")
    if require_str(get_req(root, "schema_version", "root"), "schema_version") != "c88b_ub_cert_v1"
        fail("schema_version mismatch")
    end
    if require_str(get_req(root, "constant_id", "root"), "constant_id") != "88b"
        fail("constant_id mismatch")
    end
    if require_str(get_req(root, "bound_type", "root"), "bound_type") != "upper"
        fail("bound_type mismatch")
    end
    if require_bool(get_req(root, "unconditional", "root"), "unconditional") != true
        fail("unconditional must be true for C_88b")
    end

    pt = require_dict(get_req(root, "published_theorems", "root"), "published_theorems")
    pt_sha_claimed = require_str(get_req(root, "published_theorems_sha256", "root"), "published_theorems_sha256")
    pt_sha_actual = sha256_str(canonical_json_str(pt))
    if pt_sha_claimed != PINNED_THEOREMS_SHA256
        fail("published_theorems_sha256 does not match hardcoded pin")
    end
    if pt_sha_actual != PINNED_THEOREMS_SHA256
        fail("published_theorems canonical SHA-256 mismatch")
    end

    bi17_rhs = parse_rat(get_req(pt, "BI17_Lem1_TypeI_rhs", "pt"), "BI17_Lem1_TypeI_rhs")
    bi17_sig = parse_rat(get_req(pt, "BI17_Lem1_TypeI_sigma_coeff", "pt"), "BI17_Lem1_TypeI_sigma_coeff")
    bi17_om  = parse_rat(get_req(pt, "BI17_Lem1_TypeI_omega_coeff", "pt"), "BI17_Lem1_TypeI_omega_coeff")
    bi17_de  = parse_rat(get_req(pt, "BI17_Lem1_TypeI_delta_coeff", "pt"), "BI17_Lem1_TypeI_delta_coeff")

    pol_iv_om = parse_rat(get_req(pt, "Pol14b_Thm2_8_iv_omega_coeff", "pt"), "Pol14b_Thm2_8_iv_omega_coeff")
    pol_iv_de = parse_rat(get_req(pt, "Pol14b_Thm2_8_iv_delta_coeff", "pt"), "Pol14b_Thm2_8_iv_delta_coeff")

    pol_v_om   = parse_rat(get_req(pt, "Pol14b_Thm2_8_v_omega_coeff", "pt"), "Pol14b_Thm2_8_v_omega_coeff")
    pol_v_xi3  = parse_rat(get_req(pt, "Pol14b_Thm2_8_v_xi3_coeff", "pt"), "Pol14b_Thm2_8_v_xi3_coeff")
    pol_v_de   = parse_rat(get_req(pt, "Pol14b_Thm2_8_v_delta_coeff", "pt"), "Pol14b_Thm2_8_v_delta_coeff")
    pol_v_rhs  = parse_rat(get_req(pt, "Pol14b_Thm2_8_v_rhs", "pt"), "Pol14b_Thm2_8_v_rhs")
    pol_v_wmax = parse_rat(get_req(pt, "Pol14b_Thm2_8_v_omega_max", "pt"), "Pol14b_Thm2_8_v_omega_max")

    sta_a_om  = parse_rat(get_req(pt, "Sta25_Prop1_a_omega_coeff", "pt"), "Sta25_Prop1_a_omega_coeff")
    sta_a_de  = parse_rat(get_req(pt, "Sta25_Prop1_a_delta_coeff", "pt"), "Sta25_Prop1_a_delta_coeff")
    sta_b_om  = parse_rat(get_req(pt, "Sta25_Prop1_b_omega_coeff", "pt"), "Sta25_Prop1_b_omega_coeff")
    sta_b_de  = parse_rat(get_req(pt, "Sta25_Prop1_b_delta_coeff", "pt"), "Sta25_Prop1_b_delta_coeff")
    sta_b_sig = parse_rat(get_req(pt, "Sta25_Prop1_b_sigma_coeff", "pt"), "Sta25_Prop1_b_sigma_coeff")
    sta_c_om  = parse_rat(get_req(pt, "Sta25_Prop1_c_omega_coeff", "pt"), "Sta25_Prop1_c_omega_coeff")
    sta_c_de  = parse_rat(get_req(pt, "Sta25_Prop1_c_delta_coeff", "pt"), "Sta25_Prop1_c_delta_coeff")
    sta_c_sig = parse_rat(get_req(pt, "Sta25_Prop1_c_sigma_coeff", "pt"), "Sta25_Prop1_c_sigma_coeff")
    sota_pinned = parse_rat(get_req(pt, "Sta25_published_sota_ub", "pt"), "Sta25_published_sota_ub")

    params = require_dict(get_req(root, "parameters", "root"), "parameters")
    omega      = parse_rat(get_req(params, "omega", "params"), "omega")
    delta      = parse_rat(get_req(params, "delta", "params"), "delta")
    xi1        = parse_rat(get_req(params, "xi1", "params"), "xi1")
    xi2        = parse_rat(get_req(params, "xi2", "params"), "xi2")
    xi3        = parse_rat(get_req(params, "xi3", "params"), "xi3")
    kuhn_n     = parse_bounded_int(get_req(params, "kuhn_subdivisions", "params"), 1, 8, "kuhn_subdivisions")
    claimed_ub = parse_rat(get_req(params, "claimed_ub", "params"), "claimed_ub")
    sota_ub    = parse_rat(get_req(params, "sota_ub", "params"), "sota_ub")
    if sota_ub != sota_pinned
        fail("sota_ub does not match pinned [Sta25] value")
    end

    one  = BigInt(1) // BigInt(1)
    half = BigInt(1) // BigInt(2)
    theta = half + 2 * omega
    lam   = one - 2 * xi2
    zeta  = one - xi1 - xi2
    eta   = xi2 - (BigInt(2) // BigInt(5))

    if !(omega > 0 && delta > 0 && omega < pol_v_wmax)
        fail("Precondition failed: 0 < omega < 1/12 and delta > 0")
    end
    if !(xi1 > 0 && xi2 > 0 && xi3 > 0 && xi1 < xi2 && xi2 + delta < xi3 && xi3 < half)
        fail("Precondition failed: parameter ordering")
    end
    if !(bi17_sig * (half - (xi1 - delta)) + bi17_om * omega + bi17_de * delta < bi17_rhs)
        fail("Precondition failed: [BI17] Lemma 5 Type I")
    end
    eta_bi = (theta - half - (BigInt(7) // BigInt(300))) * (BigInt(120) // BigInt(17))
    if !((BigInt(0) // BigInt(1)) <= eta_bi && eta_bi < (BigInt(2) // BigInt(95)))
        fail("Precondition failed: [BI17] Lemma 5 domain 0 <= eta_bi < 2/95")
    end
    if !(theta < one - xi2)
        fail("Precondition failed: [BI17] Lemma 3 Type 0")
    end
    if !(sta_a_om * omega + sta_a_de * delta < one)
        fail("Precondition failed: [Sta25] Prop 1 (a)")
    end
    if !(sta_b_om * omega + sta_b_de * delta + sta_b_sig * (half - (xi2 - delta)) < one)
        fail("Precondition failed: [Sta25] Prop 1 (b)")
    end
    if !(sta_c_om * omega + sta_c_de * delta + sta_c_sig * (half - (xi2 - delta)) < one)
        fail("Precondition failed: [Sta25] Prop 1 (c)")
    end
    if !(pol_iv_om * omega + pol_iv_de * delta < one)
        fail("Precondition failed: [Pol14b] Thm 2.8(iv)")
    end
    if !(pol_v_om * omega + pol_v_xi3 * (xi3 + delta) + pol_v_de * delta < pol_v_rhs)
        fail("Precondition failed: [Pol14b] Thm 2.8(v) Type III")
    end

    if !(2 * xi1 + 3 * xi2 < 2)
        fail("Precondition failed: 2*xi1 + 3*xi2 < 2")
    end
    if !(xi1 + 9 * xi2 + delta < 4)
        fail("Precondition failed: xi1 + 9*xi2 + delta < 4")
    end
    if !(2 * xi1 + xi2 > 1)
        fail("Precondition failed: 2*xi1 + xi2 > 1")
    end
    if !(17 * xi2 < 7)
        fail("Precondition failed: 17*xi2 < 7")
    end
    if !(lam > (BigInt(1) // BigInt(10)))
        fail("Precondition failed: 1 - 2*xi2 > 1/10")
    end
    if !(3 * xi1 + 7 * xi2 < 4)
        fail("Precondition failed: 3*xi1 + 7*xi2 < 4")
    end
    if !(eta > 0 && zeta > 0)
        fail("Precondition failed: eta > 0 and zeta > 0")
    end
    if !(BigInt(4) * zeta > one)
        fail("Precondition failed: [Sta25] Lemma 20 requires 4*zeta > 1")
    end

    perms = enumerate_5_permutations()
    if length(perms) != 120
        fail("Internal permutation enumeration count mismatch")
    end
    rho5_count = 0
    rho6_count = 0
    for p in perms
        if p[1] > p[2] && p[2] > p[3] && p[3] > p[4] && p[5] > p[4]
            rho5_count += 1
        end
        if p[1] > p[2] && p[3] > p[2] && p[5] > p[4]
            rho6_count += 1
        end
    end
    total_mult = rho5_count + rho6_count
    if rho5_count != 4 || rho6_count != 20 || total_mult != 24
        fail("Dynamic permutation multiplicity check failed")
    end

    v_raw = require_list(get_req(root, "simplex_vertices_r4", "root"), "simplex_vertices_r4")
    if length(v_raw) != 5
        fail("simplex_vertices_r4 must have exactly 5 vertices")
    end
    vs = Vector{Vector{Rational{BigInt}}}()
    for r in 1:5
        vr = require_list(v_raw[r], "vertex")
        if length(vr) != 4
            fail("vertex must have 4 coordinates")
        end
        coords = [parse_rat(vr[j], "vertex_coord") for j in 1:4]
        b5 = one - (coords[1] + coords[2] + coords[3] + coords[4])
        for j in 1:4
            if coords[j] <= 0
                fail("vertex coordinate must be strictly positive")
            end
        end
        if b5 < lam || b5 <= 0
            fail("vertex violates b5 >= 1 - 2*xi2 > 0")
        end
        push!(vs, coords)
    end

    anti_diag = Rational{BigInt}[]
    for r in 1:5
        b1, b2, b3, b4 = vs[r][1], vs[r][2], vs[r][3], vs[r][4]
        b5 = one - (b1 + b2 + b3 + b4)
        slacks = [b1 - b2, b2 - b3, b3 - b4, b4 - b5, xi2 - b1 - b2]
        for c in 1:5
            if c == 6 - r
                if slacks[c] <= 0
                    fail("Facet slack anti-diagonal must be strictly positive")
                end
                push!(anti_diag, slacks[c])
            else
                if slacks[c] != 0
                    fail("Facet slack off-anti-diagonal must vanish")
                end
            end
        end
    end

    z0 = BigInt(0) // BigInt(1)
    test_pts = [
        [z0, z0, z0, z0],
        [one, z0, z0, z0],
        [z0, one, z0, z0],
        [z0, z0, one, z0],
        [z0, z0, z0, one],
    ]
    for pt_x in test_pts
        b1, b2, b3, b4 = pt_x[1], pt_x[2], pt_x[3], pt_x[4]
        b5 = one - (b1 + b2 + b3 + b4)
        sl = [b1 - b2, b2 - b3, b3 - b4, b4 - b5, xi2 - b1 - b2]
        lam_sum = z0
        recon = [z0, z0, z0, z0]
        for r in 1:5
            lr = sl[6 - r] // anti_diag[r]
            lam_sum += lr
            for j in 1:4
                recon[j] += lr * vs[r][j]
            end
        end
        if lam_sum != one
            fail("Barycentric coordinate sum != 1")
        end
        for j in 1:4
            if recon[j] != pt_x[j]
                fail("Barycentric reconstruction mismatch")
            end
        end
    end

    edge_mat = [[vs[k][j] - vs[1][j] for j in 1:4] for k in 2:5]
    det_val = exact_det4(edge_mat)
    vol = abs(det_val) // BigInt(24)
    if vol <= 0
        fail("Degenerate 4-simplex volume")
    end
    vol_formula = (BigInt(125) // BigInt(3456)) * (eta ^ 4)
    if vol != vol_formula
        fail("Volume determinant does not match closed-form (125/3456)*eta^4")
    end

    perms4 = NTuple{4, Int}[]
    used4 = falses(4)
    cur4 = zeros(Int, 4)
    function bt4(depth::Int)
        if depth > 4
            push!(perms4, (cur4[1], cur4[2], cur4[3], cur4[4]))
            return
        end
        for x in 1:4
            if !used4[x]
                used4[x] = true
                cur4[depth] = x
                bt4(depth + 1)
                used4[x] = false
            end
        end
    end
    bt4(1)
    if length(perms4) != 24
        fail("Internal 4-permutation enumeration mismatch")
    end

    f_cache = Dict{NTuple{4, Int}, Rational{BigInt}}()
    function eval_bary_f(u::NTuple{4, Int})::Rational{BigInt}
        if haskey(f_cache, u)
            return f_cache[u]
        end
        ws = (kuhn_n - u[4], u[4] - u[3], u[3] - u[2], u[2] - u[1], u[1])
        pt = Vector{Rational{BigInt}}(undef, 4)
        for j in 1:4
            acc = z0
            for r in 1:5
                acc += BigInt(ws[r]) * vs[r][j]
            end
            pt[j] = acc // BigInt(kuhn_n)
        end
        b5 = one - (pt[1] + pt[2] + pt[3] + pt[4])
        if pt[1] <= 0 || pt[2] <= 0 || pt[3] <= 0 || pt[4] <= 0 || b5 <= 0
            fail("Kuhn sub-simplex vertex outside positive orthant")
        end
        fv = one // (pt[1] * pt[2] * pt[3] * pt[4] * b5)
        f_cache[u] = fv
        return fv
    end

    sub_count = 0
    tot_f = z0
    for c0 in 0:(kuhn_n - 1)
        for c1 in c0:(kuhn_n - 1)
            for c2 in c1:(kuhn_n - 1)
                for c3 in c2:(kuhn_n - 1)
                    for pi in perms4
                        cur_u = [c0, c1, c2, c3]
                        verts = NTuple{4, Int}[(c0, c1, c2, c3)]
                        ok = true
                        for st in pi
                            cur_u[st] += 1
                            if !(cur_u[1] <= cur_u[2] && cur_u[2] <= cur_u[3] && cur_u[3] <= cur_u[4])
                                ok = false
                                break
                            end
                            push!(verts, (cur_u[1], cur_u[2], cur_u[3], cur_u[4]))
                        end
                        if ok
                            sub_count += 1
                            for vt in verts
                                tot_f += eval_bary_f(vt)
                            end
                        end
                    end
                end
            end
        end
    end
    if sub_count != kuhn_n ^ 4
        fail("Kuhn 4-simplex subdivision count != kuhn_n^4")
    end
    c1_up = (BigInt(total_mult) // BigInt(5 * sub_count)) * vol * tot_f

    centroid = [sum([vs[r][j] for r in 1:5]) // BigInt(5) for j in 1:4]
    bc5 = one - (centroid[1] + centroid[2] + centroid[3] + centroid[4])
    f_cent = one // (centroid[1] * centroid[2] * centroid[3] * centroid[4] * bc5)
    c1_lb = BigInt(total_mult) * vol * f_cent

    if !(z0 < c1_lb && c1_lb < c1_up && c1_up < one)
        fail("Invalid c1 bracket")
    end

    c0_up = (BigInt(2) // BigInt(1)) // (theta * (one - c1_up))
    if !(c0_up < claimed_ub)
        fail("Certified c0_up >= claimed_ub")
    end
    if !(claimed_ub < sota_ub)
        fail("claimed_ub does not strictly beat sota_ub")
    end

    dw = require_dict(get_req(root, "derived_witness", "root"), "derived_witness")
    if parse_rat(get_req(dw, "theta", "dw"), "dw.theta") != theta
        fail("derived_witness.theta mismatch")
    end
    if parse_rat(get_req(dw, "eta", "dw"), "dw.eta") != eta
        fail("derived_witness.eta mismatch")
    end
    if parse_rat(get_req(dw, "vol_4simplex", "dw"), "dw.vol_4simplex") != vol
        fail("derived_witness.vol_4simplex mismatch")
    end
    if parse_bounded_int(get_req(dw, "kuhn_subsimplex_count", "dw"), 1, 4096, "dw.kuhn_subsimplex_count") != sub_count
        fail("derived_witness.kuhn_subsimplex_count mismatch")
    end
    if parse_rat(get_req(dw, "c1_lower_jensen", "dw"), "dw.c1_lower_jensen") != c1_lb
        fail("derived_witness.c1_lower_jensen mismatch")
    end
    if parse_rat(get_req(dw, "c1_upper_hh", "dw"), "dw.c1_upper_hh") != c1_up
        fail("derived_witness.c1_upper_hh mismatch")
    end
    if parse_rat(get_req(dw, "c0_upper_exact", "dw"), "dw.c0_upper_exact") != c0_up
        fail("derived_witness.c0_upper_exact mismatch")
    end
    if parse_rat(get_req(dw, "strict_improvement_vs_sota", "dw"), "dw.gain") != sota_ub - claimed_ub
        fail("derived_witness.strict_improvement_vs_sota mismatch")
    end
    if parse_bounded_int(get_req(dw, "rho5_permutation_count", "dw"), 0, 120, "dw.rho5") != rho5_count
        fail("derived_witness.rho5_permutation_count mismatch")
    end
    if parse_bounded_int(get_req(dw, "rho6_permutation_count", "dw"), 0, 120, "dw.rho6") != rho6_count
        fail("derived_witness.rho6_permutation_count mismatch")
    end
    if parse_bounded_int(get_req(dw, "total_permutation_multiplicity", "dw"), 0, 120, "dw.total") != total_mult
        fail("derived_witness.total_permutation_multiplicity mismatch")
    end

    return (
        pt_sha = pt_sha_actual,
        theta = theta,
        c1_lb = c1_lb,
        c1_up = c1_up,
        c0_up = c0_up,
        claimed_ub = claimed_ub,
        sota_ub = sota_ub,
        gain = sota_ub - claimed_ub,
        rho5 = rho5_count,
        rho6 = rho6_count,
        mult = total_mult,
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
    expect_reject("NC-01_float_literal", () -> strict_json_loads_str("{\"x\": 3.8072}"))
    expect_reject("NC-02_sci_notation", () -> strict_json_loads_str("{\"x\": 1E9}"))
    expect_reject("NC-03_nan_token", () -> strict_json_loads_str("{\"x\": NaN}"))
    expect_reject("NC-04_nested_dup_key", () -> strict_json_loads_str("{\"a\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC-05_invalid_unicode", () -> strict_json_loads_str("{\"s\": \"\\uZZZZ\"}"))
    expect_reject("NC-06_lone_surrogate", () -> strict_json_loads_str("{\"s\": \"\\uD800\"}"))
    expect_reject("NC-07_non_ascii_digit", () -> parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", () -> parse_rat("\u00b2/3", "nc08"))

    c = deepcopy(base_cert); c["parameters"]["omega"] = BigInt(1)
    expect_reject("NC-09_raw_int_rat", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["derived_witness"]["rho5_permutation_count"] = true
    expect_reject("NC-10_bool_int", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["published_theorems"]["Sta25_Prop1_c_omega_coeff"] = "63/1"
    expect_reject("NC-11_forged_theorem_pin", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["omega"] = "1/78"
    expect_reject("NC-12_omega_past_barrier", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["xi1"] = "1/3"
    expect_reject("NC-13_typeI_violation", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["xi3"] = c["parameters"]["xi2"]
    expect_reject("NC-14_xi2_ge_xi3", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["simplex_vertices_r4"][1][1] = "200001/1000000"
    expect_reject("NC-15_perturbed_vertex", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["claimed_ub"] = "3807235/1000000"
    expect_reject("NC-16_unjustified_ub", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["claimed_ub"] = "38075/10000"
    expect_reject("NC-17_no_sota_gain", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["derived_witness"]["rho5_permutation_count"] = BigInt(10) ^ 40
    expect_reject("NC-18_huge_int_bounds", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["xi1"] = "7/20"
    expect_reject("NC-19_4zeta_le_1", () -> verify_cert_obj(c))

    return 19
end

function main()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c88b_ub_cert.json")
    try
        sha256_self_test()
        raw_bytes = read(cert_path)
        cert_sha = sha256_hex(raw_bytes)
        cert = strict_json_loads(raw_bytes)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert)

        println("C_88b UB INDEPENDENT VERIFICATION")
        println("CERT_SHA256: ", cert_sha)
        println("THEOREMS_PIN_SHA256: ", res.pt_sha)
        println("UNCONDITIONAL: true")
        println("PERMUTATIONS: rho5=", res.rho5, " rho6=", res.rho6, " total=", res.mult)
        println("THETA_DEC12: ", format_decimal_trunc(res.theta, 12))
        println("C1_LB_DEC12: ", format_decimal_trunc(res.c1_lb, 12))
        println("C1_UB_DEC12: ", format_decimal_trunc(res.c1_up, 12))
        println("C0_UB_DEC12: ", format_decimal_trunc(res.c0_up, 12))
        println("CLAIMED_UB: ", numerator(res.claimed_ub), "/", denominator(res.claimed_ub))
        println("SOTA_UB: ", numerator(res.sota_ub), "/", denominator(res.sota_ub))
        println("STRICT_GAIN: ", numerator(res.gain), "/", denominator(res.gain))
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
