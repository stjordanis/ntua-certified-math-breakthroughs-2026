#!/usr/bin/env julia
# Independent zero-float verifier (Engine 2: pure Base Julia, 0 using/import) for WR #77 (C_1c LB).
# 100% UNCONDITIONAL, 100% ORIGINAL lower bound for the Barnard-Steinerberger autocorrelation
# constant C_1c, strictly improving [Sag2026]'s exact rational bound by > +4.0342e-32.
# Zero floats, zero BigFloat, zero setrounding, zero @assert, zero using/import.

const MAX_JSON_DEPTH = 64
const MAX_INT_DIGITS = 2000
const MAX_RAT_LEN = 4096
const PINNED_SOTA_REF_SHA256 = "364bbb265cb31f5aea90ce1a81118c86dcc6ffc8da93936a230fac32ddc7e64b"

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
        if p.i > p.n || p.bytes[p.i] != 0x22; fail("JSON expected key"); end
        key = parse_string!(p)
        if haskey(obj, key); fail("JSON duplicate key: " * key); end
        skip_ws!(p)
        if p.i > p.n || p.bytes[p.i] != 0x3a; fail("JSON expected ':'"); end
        p.i += 1; obj[key] = parse_value!(p, depth); skip_ws!(p)
        if p.i > p.n; fail("JSON unterminated object"); end
        b = p.bytes[p.i]
        if b == 0x7d; p.i += 1; return obj
        elseif b == 0x2c; p.i += 1
        else fail("JSON expected ',' or '}'")
        end
    end
end

function parse_value!(p::StrictJsonParser, depth::Int)::Any
    if depth > MAX_JSON_DEPTH; fail("JSON depth exceeded"); end
    skip_ws!(p)
    if p.i > p.n; fail("JSON unexpected EOF"); end
    b = p.bytes[p.i]
    if b == 0x7b; return parse_object!(p, depth + 1)
    elseif b == 0x5b; return parse_array!(p, depth + 1)
    elseif b == 0x22; return parse_string!(p)
    elseif b == 0x74
        if p.i + 3 <= p.n && p.bytes[p.i:p.i+3] == UInt8[0x74, 0x72, 0x75, 0x65]; p.i += 4; return true; end
        fail("JSON invalid literal")
    elseif b == 0x66
        if p.i + 4 <= p.n && p.bytes[p.i:p.i+4] == UInt8[0x66, 0x61, 0x6c, 0x73, 0x65]; p.i += 5; return false; end
        fail("JSON invalid literal")
    elseif b == 0x6e
        if p.i + 3 <= p.n && p.bytes[p.i:p.i+3] == UInt8[0x6e, 0x75, 0x6c, 0x6c]; p.i += 4; return nothing; end
        fail("JSON invalid literal")
    elseif b == 0x2d || (0x30 <= b <= 0x39); return parse_integer!(p)
    else fail("JSON unexpected byte")
    end
end

function strict_json_loads(raw_bytes::Vector{UInt8})::Any
    if !isvalid(String, raw_bytes); fail("JSON invalid UTF-8"); end
    p = StrictJsonParser(raw_bytes, length(raw_bytes), 1)
    val = parse_value!(p, 0); skip_ws!(p)
    if p.i <= p.n; fail("JSON trailing data"); end
    return val
end

strict_json_loads_str(s::String) = strict_json_loads(Vector{UInt8}(codeunits(s)))

function canonical_json_str(obj)::String
    if obj isa Dict{String, Any}
        ks = sort(collect(keys(obj)))
        return "{" * join([canonical_json_str(k) * ":" * canonical_json_str(obj[k]) for k in ks], ",") * "}"
    elseif obj isa Vector
        return "[" * join([canonical_json_str(x) for x in obj], ",") * "]"
    elseif obj isa String
        io = IOBuffer(); write(io, '"')
        for ch in obj
            o = UInt32(ch)
            if ch == '"'; write(io, "\\\"")
            elseif ch == '\\'; write(io, "\\\\")
            elseif ch == '\b'; write(io, "\\b")
            elseif ch == '\f'; write(io, "\\f")
            elseif ch == '\n'; write(io, "\\n")
            elseif ch == '\r'; write(io, "\\r")
            elseif ch == '\t'; write(io, "\\t")
            elseif o < 0x20; write(io, "\\u" * string(o, base=16, pad=4))
            else write(io, ch)
            end
        end
        write(io, '"'); return String(take!(io))
    elseif obj isa Bool; return obj ? "true" : "false"
    elseif obj === nothing; return "null"
    elseif obj isa BigInt; return string(obj)
    else fail("Unsupported type in canonical JSON")
    end
end

function parse_bounded_int(val, lo::Int, hi::Int, label::String)::Int
    if !(val isa BigInt); fail(label * ": expected raw JSON integer"); end
    if val < BigInt(lo) || val > BigInt(hi); fail(label * ": integer out of bounds"); end
    return Int(val)
end

function parse_strict_uint_str(s::String, label::String, allow_zero::Bool)::BigInt
    bs = codeunits(s); n = length(bs)
    if n == 0 || n > MAX_INT_DIGITS; fail(label * ": invalid digit length"); end
    for k in 1:n
        if !(0x30 <= bs[k] <= 0x39); fail(label * ": non-ASCII digit"); end
    end
    if n > 1 && bs[1] == 0x30; fail(label * ": leading zero"); end
    v = parse(BigInt, s)
    if !allow_zero && v == 0; fail(label * ": zero forbidden"); end
    return v
end

function parse_signed_int_str(val, label::String)::BigInt
    if !(val isa String); fail(label * ": expected integer string"); end
    if ncodeunits(val) == 0 || ncodeunits(val) > MAX_INT_DIGITS + 1
        fail(label * ": length out of bounds")
    end
    s = val; neg = false
    if codeunit(s, 1) == 0x2d
        neg = true; s = String(SubString(s, 2))
        if s == "0"; fail(label * ": negative zero"); end
    end
    v = parse_strict_uint_str(s, label, true)
    return neg ? -v : v
end

function parse_rat(val, label::String)::Rational{BigInt}
    if !(val isa String); fail(label * ": expected rational string"); end
    if ncodeunits(val) == 0 || ncodeunits(val) > MAX_RAT_LEN; fail(label * ": length out of bounds"); end
    parts = split(val, '/')
    if length(parts) != 2; fail(label * ": malformed rational"); end
    num_s = String(parts[1]); den_s = String(parts[2])
    neg = false
    if ncodeunits(num_s) > 0 && codeunit(num_s, 1) == 0x2d
        neg = true; num_s = String(SubString(num_s, 2))
        if num_s == "0"; fail(label * ": negative zero"); end
    end
    num = parse_strict_uint_str(num_s, label * ".num", true)
    den = parse_strict_uint_str(den_s, label * ".den", false)
    if neg; num = -num; end
    r = num // den
    if numerator(r) != num || denominator(r) != den; fail(label * ": not reduced"); end
    return r
end

require_dict(v, l::String) = (v isa Dict{String, Any}) ? v : fail(l * ": expected object")
require_list(v, l::String) = (v isa Vector{Any}) ? v : fail(l * ": expected array")
require_str(v, l::String)  = (v isa String) ? v : fail(l * ": expected string")
require_bool(v, l::String) = (v isa Bool) ? v : fail(l * ": expected bool")
get_req(d::Dict{String, Any}, k::String, l::String) = haskey(d, k) ? d[k] : fail(l * ": missing " * k)

function format_decimal_trunc(f::Rational{BigInt}, digits::Int)::String
    if f < 0; fail("format_decimal_trunc expects nonnegative"); end
    scale = BigInt(10) ^ digits
    scaled = div(numerator(f) * scale, denominator(f))
    return string(div(scaled, scale)) * "." * lpad(string(mod(scaled, scale)), digits, '0')
end

function build_comb_fact(maxk::Int)
    fact = Vector{BigInt}(undef, maxk + 1)
    fact[1] = BigInt(1)
    for k in 1:maxk
        fact[k + 1] = fact[k] * BigInt(k)
    end
    comb = [zeros(BigInt, maxk + 1) for _ in 1:(maxk + 1)]
    for n in 0:maxk
        comb[n + 1][1] = BigInt(1)
        comb[n + 1][n + 1] = BigInt(1)
        for k in 1:(n - 1)
            comb[n + 1][k + 1] = comb[n][k] + comb[n][k + 1]
        end
    end
    return fact, comb
end

function monomial_to_bernstein(coeffs::Vector{Rational{BigInt}}, comb::Vector{Vector{BigInt}})::Vector{Rational{BigInt}}
    deg = length(coeffs) - 1
    z0 = BigInt(0) // BigInt(1)
    B = fill(z0, deg + 1)
    for j in 0:deg
        s = z0
        for k in 0:j
            s += coeffs[k + 1] * (comb[j + 1][k + 1] // comb[deg + 1][k + 1])
        end
        B[j + 1] = s
    end
    return B
end

function bernstein_split(B::Vector{Rational{BigInt}})
    n = length(B)
    tri = Vector{Vector{Rational{BigInt}}}(undef, n)
    tri[1] = copy(B)
    two = BigInt(2)
    for r in 2:n
        prev = tri[r - 1]
        cur = Vector{Rational{BigInt}}(undef, n - r + 1)
        for i in 1:(n - r + 1)
            cur[i] = (prev[i] + prev[i + 1]) // two
        end
        tri[r] = cur
    end
    L_b = [tri[r][1] for r in 1:n]
    R_b = [tri[n - r + 1][r] for r in 1:n]
    return L_b, R_b
end

function prove_nonneg_bernstein(B::Vector{Rational{BigInt}}, max_depth::Int)::Tuple{Bool, Int}
    z0 = BigInt(0) // BigInt(1)
    stack = Tuple{Vector{Rational{BigInt}}, Int}[(B, 0)]
    subs = 0
    while !isempty(stack)
        cur, depth = pop!(stack)
        all_ge = true
        for v in cur
            if v < z0; all_ge = false; break; end
        end
        if all_ge; continue; end
        if cur[1] < z0 || cur[end] < z0; return (false, subs); end
        if depth >= max_depth; return (false, subs); end
        L_b, R_b = bernstein_split(cur)
        subs += 1
        push!(stack, (R_b, depth + 1))
        push!(stack, (L_b, depth + 1))
    end
    return (true, subs)
end

function verify_cert_obj(cert, check_convolution::Bool)
    root = require_dict(cert, "root")
    if require_str(get_req(root, "schema_version", "root"), "schema_version") != "c1c_lb_cert_v1"
        fail("schema_version mismatch")
    end
    if require_str(get_req(root, "constant_id", "root"), "constant_id") != "1c"
        fail("constant_id mismatch")
    end
    if require_str(get_req(root, "bound_type", "root"), "bound_type") != "lower"
        fail("bound_type mismatch")
    end
    if require_bool(get_req(root, "unconditional", "root"), "unconditional") != true
        fail("unconditional must be true for C_1c LB")
    end

    sref = require_dict(get_req(root, "sota_reference", "root"), "sota_reference")
    sref_sha_claimed = require_str(get_req(root, "sota_reference_sha256", "root"), "sota_reference_sha256")
    sref_sha_actual = sha256_str(canonical_json_str(sref))
    if sref_sha_claimed != PINNED_SOTA_REF_SHA256; fail("sota_reference_sha256 pin mismatch"); end
    if sref_sha_actual != PINNED_SOTA_REF_SHA256; fail("sota_reference canonical SHA-256 mismatch"); end
    sag_bound = parse_rat(get_req(sref, "bound", "sref"), "sota_reference.bound")

    con = require_dict(get_req(root, "construction", "root"), "construction")
    D          = parse_bounded_int(get_req(con, "degree", "con"), 1, 40, "degree")
    B_t        = parse_bounded_int(get_req(con, "t1_bits", "con"), 10, 256, "t1_bits")
    B_s        = parse_bounded_int(get_req(con, "s_bits", "con"), 10, 512, "s_bits")
    B_c        = parse_bounded_int(get_req(con, "coeff_bits", "con"), 10, 512, "coeff_bits")
    t1_num     = parse_signed_int_str(get_req(con, "t1_num", "con"), "t1_num")
    T_int      = parse_signed_int_str(get_req(con, "T_int", "con"), "T_int")
    margin     = parse_rat(get_req(con, "margin", "con"), "margin")
    claimed_lb = parse_rat(get_req(con, "claimed_lb", "con"), "claimed_lb")

    z0 = BigInt(0) // BigInt(1)
    one = BigInt(1) // BigInt(1)
    if t1_num <= 0 || T_int <= 0 || margin < z0
        fail("t1_num, T_int must be > 0 and margin >= 0")
    end

    scale_t = BigInt(1) << B_t
    scale_s = BigInt(1) << B_s
    scale_c = BigInt(1) << B_c
    t1_q = t1_num // scale_t
    s_q  = BigInt(1) // scale_s
    T_q  = T_int // scale_c
    T_cert = T_q - margin
    if !(T_cert > z0); fail("T_cert must be strictly positive"); end

    bpts_h = Rational{BigInt}[
        t1_q, one - 5 * t1_q, 2 * t1_q, one - 4 * t1_q, 3 * t1_q,
        one - 3 * t1_q, 4 * t1_q, one - 2 * t1_q, 5 * t1_q, one - t1_q,
        one + s_q // BigInt(2),
    ]
    if !(s_q // BigInt(2) < bpts_h[1])
        fail("Spike overlaps support of h")
    end
    for i in 1:(length(bpts_h) - 1)
        if !(bpts_h[i] < bpts_h[i + 1])
            fail("Breakpoints not strictly increasing")
        end
    end

    pcs_raw = require_list(get_req(con, "pieces_v_int", "con"), "pieces_v_int")
    if length(pcs_raw) != 9; fail("pieces_v_int must have 9 pieces"); end
    pieces_v_int = Vector{Vector{BigInt}}(undef, 9)
    for i in 1:9
        row_raw = require_list(pcs_raw[i], "piece")
        if length(row_raw) != D + 1; fail("piece must have D+1 coefficients"); end
        pieces_v_int[i] = [parse_signed_int_str(row_raw[k], "coeff") for k in 1:(D + 1)]
    end

    fact, comb = build_comb_fact(2 * D + 2)

    M_exact = z0
    h_subs = 0
    for i in 1:9
        L = bpts_h[i + 1] - bpts_h[i]
        c_u = Vector{Rational{BigInt}}(undef, D + 1)
        Lp = one
        for k in 0:D
            ck = (pieces_v_int[i][k + 1] // scale_c) * Lp
            c_u[k + 1] = ck
            M_exact += ck * L // BigInt(k + 1)
            Lp *= L
        end
        ok, subs = prove_nonneg_bernstein(monomial_to_bernstein(c_u, comb), 16)
        h_subs += subs
        if !ok; fail("Piece failed exact Bernstein nonnegativity"); end
    end
    M_exact += (bpts_h[11] - bpts_h[10]) * T_q
    total_mass = one + M_exact
    bound_cert = T_cert // (total_mass * total_mass)

    if !(bound_cert >= claimed_lb); fail("Certified bound_cert < claimed_lb"); end
    if !(claimed_lb > sag_bound); fail("claimed_lb does not beat [Sag2026]"); end

    total_cells_01 = 0
    g_subs = 0
    if check_convolution
        all_pieces = Vector{Tuple{Rational{BigInt}, Rational{BigInt}, Vector{Rational{BigInt}}}}()
        push!(all_pieces, (-s_q // BigInt(2), s_q // BigInt(2), Rational{BigInt}[scale_s // BigInt(1)]))
        for i in 1:9
            push!(all_pieces, (bpts_h[i], bpts_h[i + 1], Rational{BigInt}[c // scale_c for c in pieces_v_int[i]]))
        end
        push!(all_pieces, (bpts_h[10], bpts_h[11], Rational{BigInt}[T_q]))

        jumps = Dict{Rational{BigInt}, Vector{Rational{BigInt}}}()
        for (a_p, b_p, cs_v) in all_pieces
            L = b_p - a_p
            deg = length(cs_v) - 1
            if !haskey(jumps, a_p); jumps[a_p] = fill(z0, D + 1); end
            if !haskey(jumps, b_p); jumps[b_p] = fill(z0, D + 1); end
            ja = jumps[a_p]; jb = jumps[b_p]
            for r in 0:deg
                ja[r + 1] += cs_v[r + 1] * fact[r + 1]
            end
            L_pows = Vector{Rational{BigInt}}(undef, deg + 1)
            L_pows[1] = one
            for m in 1:deg; L_pows[m + 1] = L_pows[m] * L; end
            for r in 0:deg
                val = z0
                for k in r:deg
                    val += cs_v[k + 1] * div(fact[k + 1], fact[k - r + 1]) * L_pows[k - r + 1]
                end
                jb[r + 1] -= val
            end
        end

        bp_list = sort(collect(keys(jumps)))
        lag_jumps = Dict{Rational{BigInt}, Vector{Rational{BigInt}}}()
        for bp in bp_list
            cp = jumps[bp]
            deg_p = D
            while deg_p >= 0 && cp[deg_p + 1] == z0; deg_p -= 1; end
            if deg_p < 0; continue; end
            for bq in bp_list
                cq = jumps[bq]
                deg_q = D
                while deg_q >= 0 && cq[deg_q + 1] == z0; deg_q -= 1; end
                if deg_q < 0; continue; end
                tau = bq - bp
                if !haskey(lag_jumps, tau); lag_jumps[tau] = fill(z0, 2 * D + 2); end
                jt = lag_jumps[tau]
                for r in 0:deg_p
                    cr = (r % 2 == 0) ? -cp[r + 1] : cp[r + 1]
                    if cr == z0; continue; end
                    for s in 0:deg_q
                        if cq[s + 1] != z0
                            jt[r + s + 2] += cr * cq[s + 1]
                        end
                    end
                end
            end
        end

        taus = sort(collect(keys(lag_jumps)))
        KMAX = 2 * D + 1
        A = fill(z0, KMAX + 1)
        has_cov = false
        covered_start = z0
        covered_end = z0

        for idx_t in 1:length(taus)
            tau = taus[idx_t]
            jt = lag_jumps[tau]
            for k in 1:(KMAX + 1); A[k] += jt[k]; end
            if idx_t < length(taus)
                tau_nxt = taus[idx_t + 1]
                dt = tau_nxt - tau
                if tau_nxt > z0 && tau < one
                    if tau < z0 || tau_nxt > one
                        fail("Lag mesh must align with endpoints 0 and 1")
                    end
                    if !has_cov
                        covered_start = tau; has_cov = true
                    elseif covered_end != tau
                        fail("Gap in [0, 1] lag cell coverage")
                    end
                    covered_end = tau_nxt
                    total_cells_01 += 1

                    dt_p = one
                    c_loc = Vector{Rational{BigInt}}(undef, KMAX + 1)
                    for k in 0:KMAX
                        c_loc[k + 1] = A[k + 1] * dt_p // fact[k + 1]
                        dt_p *= dt
                    end
                    deg = KMAX
                    while deg > 0 && c_loc[deg + 1] == z0; deg -= 1; end
                    c_sub = c_loc[1:(deg + 1)]
                    c_sub[1] -= T_cert
                    ok, subs = prove_nonneg_bernstein(monomial_to_bernstein(c_sub, comb), 16)
                    g_subs += subs
                    if !ok; fail("Lag cell failed exact Bernstein g(t) >= T_cert"); end
                end

                dt_pows = Vector{Rational{BigInt}}(undef, KMAX + 1)
                dt_pows[1] = one
                for m in 1:KMAX
                    dt_pows[m + 1] = dt_pows[m] * dt // BigInt(m)
                end
                A_new = fill(z0, KMAX + 1)
                for j in 0:KMAX
                    s = z0
                    for k in j:KMAX
                        if A[k + 1] != z0
                            s += A[k + 1] * dt_pows[k - j + 1]
                        end
                    end
                    A_new[j + 1] = s
                end
                A = A_new
            end
        end

        for k in 1:(KMAX + 1)
            if A[k] != z0; fail("End-of-support zero check failed"); end
        end
        if !has_cov || covered_start != z0 || covered_end != one
            fail("Lag cells did not cover exact [0, 1]")
        end

        dw = require_dict(get_req(root, "derived_witness", "root"), "derived_witness")
        if parse_bounded_int(get_req(dw, "total_lag_cells_01", "dw"), 1, 1000, "dw.cells") != total_cells_01
            fail("derived_witness.total_lag_cells_01 mismatch")
        end
    end

    return (
        sref_sha = sref_sha_actual,
        bound_cert = bound_cert,
        claimed_lb = claimed_lb,
        sag_bound = sag_bound,
        gain = claimed_lb - sag_bound,
        total_cells_01 = total_cells_01,
        h_subs = h_subs,
        g_subs = g_subs,
    )
end

function expect_reject(name::String, fn::Function)
    rejected = false
    try
        fn()
    catch e
        if e isa VerificationError; rejected = true; else rethrow(e); end
    end
    if !rejected; fail("Negative control " * name * " FAILED TO REJECT"); end
end

function run_negative_controls(base_cert::Dict{String, Any})::Int
    expect_reject("NC-01_float_literal", () -> strict_json_loads_str("{\"x\": 0.410378}"))
    expect_reject("NC-02_sci_notation", () -> strict_json_loads_str("{\"x\": 1E-32}"))
    expect_reject("NC-03_nan_token", () -> strict_json_loads_str("{\"x\": NaN}"))
    expect_reject("NC-04_nested_dup_key", () -> strict_json_loads_str("{\"a\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC-05_invalid_unicode", () -> strict_json_loads_str("{\"s\": \"\\uZZZZ\"}"))
    expect_reject("NC-06_lone_surrogate", () -> strict_json_loads_str("{\"s\": \"\\uD800\"}"))
    expect_reject("NC-07_non_ascii_digit", () -> parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", () -> parse_rat("\u00b2/3", "nc08"))

    c = deepcopy(base_cert); c["unconditional"] = false
    expect_reject("NC-09_unconditional_false", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["sota_reference"]["bound"] = "1/3"
    expect_reject("NC-10_forged_sota_pin", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["construction"]["pieces_v_int"][1][1] = "-1"
    expect_reject("NC-11_negative_h_piece", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["construction"]["t1_num"] = string(div(BigInt(1) << 72, BigInt(5)))
    expect_reject("NC-12_breakpoint_disorder", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["construction"]["claimed_lb"] = "4103782/10000000"
    expect_reject("NC-13_unjustified_lb", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["construction"]["claimed_lb"] = "410378/1000000"
    expect_reject("NC-14_no_sota_gain", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert)
    c40 = parse(BigInt, c["construction"]["pieces_v_int"][5][1])
    c["construction"]["pieces_v_int"][5][1] = string(c40 - (BigInt(1) << 145))
    expect_reject("NC-15_forged_g_below_T", () -> verify_cert_obj(c, true))

    c = deepcopy(base_cert); c["construction"]["margin"] = "-1/1000"
    expect_reject("NC-16_negative_margin", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["construction"]["T_int"] = BigInt(12345)
    expect_reject("NC-17_raw_int_str", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["construction"]["degree"] = BigInt(10) ^ 40
    expect_reject("NC-18_huge_int_bounds", () -> verify_cert_obj(c, false))

    return 18
end

function main()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c1c_lb_cert.json")
    try
        sha256_self_test()
        raw_bytes = read(cert_path)
        cert_sha = sha256_hex(raw_bytes)
        cert = strict_json_loads(raw_bytes)
        res = verify_cert_obj(cert, true)
        nc_passed = run_negative_controls(cert)

        println("C_1c LB INDEPENDENT VERIFICATION")
        println("CERT_SHA256: ", cert_sha)
        println("SOTA_PIN_SHA256: ", res.sref_sha)
        println("UNCONDITIONAL: true")
        println("LAG_CELLS_01: ", res.total_cells_01)
        println("BERNSTEIN_SPLITS: h=", res.h_subs, " g=", res.g_subs)
        println("CERT_BOUND_DEC40: ", format_decimal_trunc(res.bound_cert, 40))
        println("CLAIMED_LB_DEC40: ", format_decimal_trunc(res.claimed_lb, 40))
        println("SAG2026_LB_DEC40: ", format_decimal_trunc(res.sag_bound, 40))
        println("STRICT_GAIN_DEC40: ", format_decimal_trunc(res.gain, 40))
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
