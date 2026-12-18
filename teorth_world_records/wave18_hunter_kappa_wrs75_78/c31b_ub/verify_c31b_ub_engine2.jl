#!/usr/bin/env julia
# Independent zero-float verifier (Engine 2: pure Base Julia, 0 using/import) for WR #76 (C_31b UB).
# Certifies C_31b < 6774429586908987/10^16 = 0.6774429586908987 (strictly improving [NW2026-31b] and PR #1097).
# Conditional on [NW2026-31b] certified positive integer witness s2r_7_7_z1617_witness.u32 (MIT).
# Zero floats, zero BigFloat, zero setrounding, zero @assert, zero using/import.

const MAX_JSON_DEPTH = 64
const MAX_INT_DIGITS = 2000
const MAX_RAT_LEN = 4096
const PINNED_UPSTREAM_NW2026_SHA256 = "8e7b1789f4f2588118439361a6788fb79d307c7bc7d30d4dafe7120e4e010506"
const PINNED_WITNESS_FILE_SHA256 = "b301b4994d0286dd05ed1bf75008d9fe22c94e0b2c750011d7b9a7ab9b77dd85"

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
        fail("JSON expected quote")
    end
    p.i += 1
    out = UInt8[]
    while p.i <= p.n
        b = p.bytes[p.i]
        p.i += 1
        if b == 0x22
            s = String(out)
            if !isvalid(s); fail("JSON invalid UTF-8"); end
            return s
        elseif b < 0x20
            fail("JSON control character in string")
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
                    p.i += 2
                    low = parse_hex4!(p)
                    if !(0xdc00 <= low <= 0xdfff); fail("JSON invalid low surrogate"); end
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
        if p.i > p.n; fail("JSON trailing minus"); end
    end
    if p.bytes[p.i] == 0x30
        p.i += 1
        if p.i <= p.n && (0x30 <= p.bytes[p.i] <= 0x39)
            fail("JSON leading zero")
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
    p.i += 1; skip_ws!(p)
    arr = Any[]
    if p.i <= p.n && p.bytes[p.i] == 0x5d; p.i += 1; return arr; end
    while true
        push!(arr, parse_value!(p, depth))
        skip_ws!(p)
        if p.i > p.n; fail("JSON unterminated array"); end
        b = p.bytes[p.i]
        if b == 0x5d; p.i += 1; return arr
        elseif b == 0x2c; p.i += 1
        else fail("JSON expected ',' or ']'")
        end
    end
end

function parse_object!(p::StrictJsonParser, depth::Int)::Dict{String, Any}
    p.i += 1; skip_ws!(p)
    obj = Dict{String, Any}()
    if p.i <= p.n && p.bytes[p.i] == 0x7d; p.i += 1; return obj; end
    while true
        skip_ws!(p)
        if p.i > p.n || p.bytes[p.i] != 0x22; fail("JSON expected key"); end
        key = parse_string!(p)
        if haskey(obj, key); fail("JSON duplicate key: " * key); end
        skip_ws!(p)
        if p.i > p.n || p.bytes[p.i] != 0x3a; fail("JSON expected ':'"); end
        p.i += 1
        obj[key] = parse_value!(p, depth)
        skip_ws!(p)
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
    elseif b == 0x2d || (0x30 <= b <= 0x39)
        return parse_integer!(p)
    else
        fail("JSON unexpected byte")
    end
end

function strict_json_loads(raw_bytes::Vector{UInt8})::Any
    if !isvalid(String, raw_bytes); fail("JSON invalid UTF-8"); end
    p = StrictJsonParser(raw_bytes, length(raw_bytes), 1)
    val = parse_value!(p, 0)
    skip_ws!(p)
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

function parse_rat(val, label::String)::Rational{BigInt}
    if !(val isa String); fail(label * ": expected rational string"); end
    if ncodeunits(val) == 0 || ncodeunits(val) > MAX_RAT_LEN; fail(label * ": length out of bounds"); end
    parts = split(val, '/')
    if length(parts) != 2; fail(label * ": malformed rational"); end
    num_s = String(parts[1]); den_s = String(parts[2])
    neg = false
    if ncodeunits(num_s) > 0 && codeunit(num_s, 1) == 0x2d
        neg = true
        num_s = String(SubString(num_s, 2))
        if num_s == "0"; fail(label * ": negative zero"); end
    end
    num = parse_strict_uint_str(num_s, label * ".num", true)
    den = parse_strict_uint_str(den_s, label * ".den", false)
    if neg; num = -num; end
    r = num // den
    if numerator(r) != num || denominator(r) != den
        fail(label * ": rational must be reduced")
    end
    return r
end

require_dict(v, l::String) = (v isa Dict{String, Any}) ? v : fail(l * ": expected object")
require_str(v, l::String)  = (v isa String) ? v : fail(l * ": expected string")
require_bool(v, l::String) = (v isa Bool) ? v : fail(l * ": expected bool")
get_req(d::Dict{String, Any}, k::String, l::String) = haskey(d, k) ? d[k] : fail(l * ": missing " * k)

# ---------------------------------------------------------------------------
# Exact Zero-Float atanh Logarithm Enclosure
# ---------------------------------------------------------------------------
function log_iv(x::Rational{BigInt}, n_terms::Int)::Tuple{Rational{BigInt}, Rational{BigInt}}
    if x <= 0; fail("log_iv requires x > 0"); end
    one = BigInt(1) // BigInt(1)
    v = (x - one) // (x + one)
    v2 = v * v
    s = BigInt(0) // BigInt(1)
    vp = v
    for j in 0:(n_terms - 1)
        s += (BigInt(2) * vp) // BigInt(2 * j + 1)
        vp *= v2
    end
    av = vp < 0 ? -vp : vp
    rem = (BigInt(2) * av) // (BigInt(2 * n_terms + 1) * (one - v2))
    return (s - rem, s + rem)
end

function format_decimal_trunc(f::Rational{BigInt}, digits::Int)::String
    if f < 0; fail("format_decimal_trunc expects nonnegative"); end
    scale = BigInt(10) ^ digits
    scaled = div(numerator(f) * scale, denominator(f))
    return string(div(scaled, scale)) * "." * lpad(string(mod(scaled, scale)), digits, '0')
end

# ---------------------------------------------------------------------------
# Deterministic Zero-Float S**_{h,h} Covering Lemma Audit
# ---------------------------------------------------------------------------
function dp_extend_row(y::Vector{Int}, dy::Vector{Int}, h::Int, d::Int)::Vector{Int}
    base = zeros(Int, h + 1)
    for s in h:-1:1
        base[s] = base[s + 1] - dy[s]
    end
    out = zeros(Int, h + 1)
    out[1] = base[1]
    for s in 1:h
        if y[s] == d
            out[s + 1] = base[s] + 1
        else
            out[s + 1] = base[s + 1] >= out[s] ? base[s + 1] : out[s]
        end
    end
    return out
end

function dp_extend_col(x::Vector{Int}, dx::Vector{Int}, h::Int, d::Int)::Vector{Int}
    base = zeros(Int, h + 1)
    for r in h:-1:1
        base[r] = base[r + 1] - dx[r]
    end
    out = zeros(Int, h + 1)
    out[1] = base[1]
    for r in 1:h
        if x[r] == d
            out[r + 1] = base[r] + 1
        else
            out[r + 1] = base[r + 1] >= out[r] ? base[r + 1] : out[r]
        end
    end
    return out
end

struct S2State
    x::Vector{Int}
    y::Vector{Int}
    dx::Vector{Int}
    dy::Vector{Int}
    vm::Int
    um::Int
end

function s2_apply_closure(x::Vector{Int}, y::Vector{Int}, dx::Vector{Int}, dy::Vector{Int}, vm::Int, um::Int, h::Int)
    rf = 0; cf = 0
    for d in 0:3
        rr = dp_extend_row(y, dy, h, d)
        if rr[h + 1] >= 1; rf |= (1 << d); end
        cc = dp_extend_col(x, dx, h, d)
        if cc[h + 1] >= 1; cf |= (1 << d); end
    end
    vm2 = vm | rf
    um2 = (um != 0) ? (um | cf) : 0
    if (vm2 | um2 | cf) == 0x0f
        return nothing
    end
    return S2State(x, y, dx, dy, vm2, um2)
end

function s2_step(st::S2State, kind::Int, ch::Int, h::Int)
    rows = [dp_extend_row(st.y, st.dy, h, d) for d in 0:3]
    cols = [dp_extend_col(st.x, st.dx, h, d) for d in 0:3]
    rf = 0; cf = 0
    for d in 0:3
        if rows[d + 1][h + 1] >= 1; rf |= (1 << d); end
        if cols[d + 1][h + 1] >= 1; cf |= (1 << d); end
    end
    v_eff = st.vm | rf
    bit = 1 << ch
    rch = rows[ch + 1]
    cch = cols[ch + 1]
    if kind == 0
        if ((v_eff & bit) != 0) || rch[h + 1] != 0; return nothing; end
        nx = vcat(st.x[2:h], [ch])
        ndx = vcat(st.dx[2:h], [0])
        ndy = [rch[s + 1] - rch[s] for s in 1:h]
        return s2_apply_closure(nx, copy(st.y), ndx, ndy, v_eff, st.um | cf | bit, h)
    elseif kind == 1
        if st.um != 0 || cch[h + 1] != 0 || cch[h] >= 0; return nothing; end
        ny = vcat(st.y[2:h], [ch])
        ndy = vcat(st.dy[2:h], [0])
        ndx = [cch[r + 1] - cch[r] for r in 1:h]
        return s2_apply_closure(copy(st.x), ny, ndx, ndy, v_eff | bit, 0, h)
    elseif kind == 2
        if (((v_eff | st.um | cf) & bit) != 0) || rch[h + 1] != 0 || cch[h + 1] != 0; return nothing; end
        nx = vcat(st.x[2:h], [ch])
        ny = vcat(st.y[2:h], [ch])
        ndx = vcat([cch[r + 1] - cch[r] for r in 2:h], [1])
        ndy = vcat([rch[s + 1] - rch[s] for s in 2:h], [1])
        return s2_apply_closure(nx, ny, ndx, ndy, 0, 0, h)
    end
    return nothing
end

struct Seg
    rights::Vector{Int}
    downs::Vector{Int}
    dc::Int
end

function canonical_path_segments(X::Vector{Int}, Y::Vector{Int}, h::Int)::Vector{Seg}
    Xt = vcat(zeros(Int, h), X)
    Yt = vcat(zeros(Int, h), Y)
    nx = length(Xt); ny = length(Yt)
    F = zeros(Int, nx + 1, ny + 1)
    for i in 1:nx
        xi = Xt[i]
        for j in 1:ny
            if xi == Yt[j]
                F[i + 1, j + 1] = F[i, j] + 1
            else
                a = F[i, j + 1]; b = F[i + 1, j]
                F[i + 1, j + 1] = a >= b ? a : b
            end
        end
    end
    i = nx; j = ny
    while i > h && F[i, j + 1] == F[i + 1, j + 1]; i -= 1; end
    while j > h && F[i + 1, j] == F[i + 1, j + 1]; j -= 1; end
    steps_rev = Tuple{Int, Int}[]
    while i > h && j > h
        if F[i, j + 1] == F[i + 1, j + 1]
            push!(steps_rev, (0, Xt[i])); i -= 1
        elseif F[i + 1, j] == F[i + 1, j + 1]
            push!(steps_rev, (1, Yt[j])); j -= 1
        else
            push!(steps_rev, (2, Xt[i])); i -= 1; j -= 1
        end
    end
    while i > h; push!(steps_rev, (0, Xt[i])); i -= 1; end
    while j > h; push!(steps_rev, (1, Yt[j])); j -= 1; end
    reverse!(steps_rev)
    segs = Seg[]
    rights = Int[]; downs = Int[]
    for (kind, ch) in steps_rev
        if kind == 1
            push!(rights, ch)
        elseif kind == 0
            push!(downs, ch)
        else
            push!(segs, Seg(rights, downs, ch))
            rights = Int[]; downs = Int[]
        end
    end
    return segs
end

function check_s2_path(segs::Vector{Seg}, h::Int)::Bool
    st = S2State(zeros(Int, h), zeros(Int, h), ones(Int, h), ones(Int, h), 0, 0)
    for seg in segs
        for ch in seg.rights
            st = s2_step(st, 1, ch, h)
            if st === nothing; return false; end
        end
        for ch in seg.downs
            st = s2_step(st, 0, ch, h)
            if st === nothing; return false; end
        end
        st = s2_step(st, 2, seg.dc, h)
        if st === nothing; return false; end
    end
    return true
end

function run_covering_audit(h::Int, n_trials::Int, seed_init::Int)::NTuple{3, Int}
    rng = Int64(seed_init)
    b_min = 2 * h - 1
    n_len = 2 * h + 22
    op1_hits = 0; op2_hits = 0; kdiv1_hits = 0
    for tr in 0:(n_trials - 1)
        X = Vector{Int}(undef, n_len)
        Y = Vector{Int}(undef, n_len)
        for idx in 1:n_len
            rng = (rng * Int64(1103515245) + Int64(12345)) & Int64(0x7fffffff)
            X[idx] = Int((rng >> 16) & Int64(3))
            rng = (rng * Int64(1103515245) + Int64(12345)) & Int64(0x7fffffff)
            Y[idx] = Int((rng >> 16) & Int64(3))
        end
        c_run = (tr % 3) + 1
        pos_x = 3 + (tr % 3)
        pos_y = 3 + (div(tr, 3) % 3)
        run_len = b_min + 2 + (tr % 3)
        if (tr % 2) == 0
            for t in 0:(run_len - 1)
                if pos_x + t < n_len; X[pos_x + t + 1] = c_run; end
                if pos_y + t < n_len; Y[pos_y + t + 1] = c_run; end
            end
        else
            for t in 0:(run_len - 1)
                if pos_x + t < n_len; X[pos_x + t + 1] = c_run; end
            end
            for t in 0:b_min
                if pos_y + t < n_len; Y[pos_y + t + 1] = c_run; end
            end
            if pos_y + h + 1 < n_len
                Y[pos_y + h + 2] = (c_run + 1) & 3
            end
        end
        segs = canonical_path_segments(X, Y, h)
        if !check_s2_path(segs, h)
            fail("Covering audit base canonical path rejected")
        end
        new_segs = Seg[]
        idx = 1
        m = length(segs)
        while idx <= m
            c0 = segs[idx].dc
            j = idx + 1
            while j <= m && segs[j].dc == c0 && isempty(segs[j].downs)
                j += 1
            end
            p = j - idx
            if p >= b_min + 1
                w = p - b_min
                all_empty_right = true
                for k_i in (idx + h + w):(j - 1)
                    if !isempty(segs[k_i].rights); all_empty_right = false; end
                end
                if all_empty_right; kdiv1_hits += 1; end
                op2_hits += 1
                for k_i in idx:(idx + h - 1); push!(new_segs, segs[k_i]); end
                for k_i in (idx + h + w):(j - 1); push!(new_segs, segs[k_i]); end
            else
                for k_i in idx:(j - 1); push!(new_segs, segs[k_i]); end
            end
            if j <= m
                dn = segs[j].downs
                lead = 0
                while lead < length(dn) && dn[lead + 1] == c0
                    lead += 1
                end
                if lead >= 2
                    segs[j] = Seg(segs[j].rights, dn[2:end], segs[j].dc)
                    op1_hits += 1
                end
            end
            idx = j
        end
        if !check_s2_path(new_segs, h)
            fail("Covering audit shortened path rejected")
        end
    end
    return (op1_hits, op2_hits, kdiv1_hits)
end

function verify_cert_obj(cert, run_audit::Bool)
    root = require_dict(cert, "root")
    if require_str(get_req(root, "schema_version", "root"), "schema_version") != "c31b_ub_cert_v1"
        fail("schema_version mismatch")
    end
    if require_str(get_req(root, "constant_id", "root"), "constant_id") != "31b"
        fail("constant_id mismatch")
    end
    if require_str(get_req(root, "bound_type", "root"), "bound_type") != "upper"
        fail("bound_type mismatch")
    end
    if require_bool(get_req(root, "unconditional", "root"), "unconditional") != false
        fail("unconditional must be false for C_31b")
    end

    up = require_dict(get_req(root, "upstream_nw2026", "root"), "upstream_nw2026")
    up_sha_claimed = require_str(get_req(root, "upstream_nw2026_sha256", "root"), "upstream_nw2026_sha256")
    up_sha_actual = sha256_str(canonical_json_str(up))
    if up_sha_claimed != PINNED_UPSTREAM_NW2026_SHA256
        fail("upstream_nw2026_sha256 pin mismatch")
    end
    if up_sha_actual != PINNED_UPSTREAM_NW2026_SHA256
        fail("upstream_nw2026 canonical SHA-256 mismatch")
    end
    if require_str(get_req(up, "witness_sha256", "up"), "witness_sha256") != PINNED_WITNESS_FILE_SHA256
        fail("witness_sha256 pin mismatch")
    end
    if require_str(get_req(up, "license", "up"), "license") != "MIT"
        fail("upstream license must be MIT")
    end

    h_up = parse_bounded_int(get_req(up, "h", "up"), 1, 20, "up.h")
    n_states = parse_bounded_int(get_req(up, "n_states", "up"), 1, 10^12, "up.n_states")
    z = parse_rat(get_req(up, "z", "up"), "up.z")
    lam = parse_rat(get_req(up, "lambda", "up"), "up.lambda")

    rp = require_dict(get_req(root, "redistribution_parameters", "root"), "redistribution_parameters")
    alpha       = parse_bounded_int(get_req(rp, "alphabet_size", "rp"), 4, 4, "alphabet_size")
    h           = parse_bounded_int(get_req(rp, "h", "rp"), 1, 20, "h")
    b           = parse_bounded_int(get_req(rp, "b", "rp"), 1, 40, "b")
    a           = parse_bounded_int(get_req(rp, "a", "rp"), 1, 20, "a")
    k           = parse_bounded_int(get_req(rp, "k", "rp"), 1, 60, "k")
    n_log       = parse_bounded_int(get_req(rp, "log_atanh_terms", "rp"), 40, 200, "log_atanh_terms")
    n_ser       = parse_bounded_int(get_req(rp, "series_terms", "rp"), 60, 400, "series_terms")
    n_z0        = parse_bounded_int(get_req(rp, "z0_tail_terms", "rp"), 20, 200, "z0_tail_terms")
    slice_max_t = parse_bounded_int(get_req(rp, "slice_check_max_t", "rp"), 5, 50, "slice_check_max_t")
    claimed_ub  = parse_rat(get_req(rp, "claimed_ub", "rp"), "claimed_ub")
    sota_disp   = parse_rat(get_req(rp, "sota_displayed_ub", "rp"), "sota_displayed_ub")

    if h != h_up || alpha != 4; fail("h/alphabet mismatch"); end
    if b != 2 * h - 1; fail("b must equal 2h - 1"); end
    if k != b + a - 1; fail("k must equal b + a - 1"); end

    one = BigInt(1) // BigInt(1)
    z0 = BigInt(0) // BigInt(1)
    quarter = BigInt(1) // BigInt(4)
    if !(z0 < z && z < quarter && z0 < lam && lam < one && 3 * z < one)
        fail("Invalid base (z, lambda) domain")
    end
    r = (z * z) // (lam * (one - 3 * z))
    if !(z < r && r < quarter); fail("Precondition z < r < 1/4 failed"); end
    q = z // r
    theta = q ^ a
    if !(z0 < q && q < one && z0 < theta && theta < one)
        fail("Precondition 0 < q, theta < 1 failed")
    end
    H = one // (one - r) - theta // (one - z)
    if !(H > z0); fail("Precondition H > 0 failed"); end
    if r * q != z; fail("Identity r * q == z failed"); end

    g0 = (BigInt(3) // BigInt(4)) // ((one - theta) // H)
    g1 = (BigInt(3) // BigInt(16)) // (r * (one - theta * q) // H)
    g2 = (BigInt(3) // BigInt(64)) // ((r * r) * (one - theta * q * q) // H)
    if !(g0 < one && one < g1 && g1 < g2); fail("Precondition g0 < 1 < g1 < g2 failed"); end
    if !(g1 // g0 < one // (4 * r)); fail("Ratio bound g1/g0 < 1/(4r) failed"); end

    r_am1 = r ^ (a - 1)
    scale_slice = (r_am1 * H) // (one - q)
    for t in 0:slice_max_t
        m_deg = a - 1 + t
        lhs = z0
        for s in 0:m_deg
            lhs += (r ^ (m_deg - s)) * (z ^ s)
        end
        Qt = (r ^ t) * (one - theta * (q ^ t)) // H
        if lhs != scale_slice * Qt
            fail("Slice-mass identity failed")
        end
    end

    z0_partial = z0
    q_over_4 = q // BigInt(4)
    q_pow = one
    q4_pow = one
    for t in 0:(n_z0 - 1)
        z0_partial += ((BigInt(3) // BigInt(4)) * H * q4_pow) // (one - theta * q_pow)
        q_pow *= q
        q4_pow *= q_over_4
    end
    z0_tail_ub = ((BigInt(3) // BigInt(4)) * H * q4_pow) // ((one - theta * q_pow) * (one - q_over_4))
    z0_ub = z0_partial + z0_tail_ub - one // (one - z)
    if !(z0_ub < z0); fail("Direct Z(0) < 0 condition failed"); end

    l4z_lo, l4z_hi   = log_iv(4 * z, n_log)
    llam_lo, llam_hi = log_iv(lam, n_log)
    l3h4_lo, l3h4_hi = log_iv((BigInt(3) // BigInt(4)) * H, n_log)
    l4r_lo, l4r_hi   = log_iv(4 * r, n_log)
    if !(l4z_hi < z0 && llam_hi < z0); fail("Expected log(4z) < 0 and log(lambda) < 0"); end

    ser_lo = z0
    th_d = theta
    q_d = q
    for d in 1:n_ser
        ser_lo += (BigInt(3) * th_d) // (BigInt(d) * (BigInt(4) - q_d))
        th_d *= theta
        q_d *= q
    end
    ser_hi = ser_lo + th_d // (BigInt(n_ser + 1) * (one - theta))

    delta_lo = l3h4_lo - (BigInt(1) // BigInt(3)) * l4r_hi + ser_lo
    delta_hi = l3h4_hi - (BigInt(1) // BigInt(3)) * l4r_lo + ser_hi
    if !(delta_lo > z0); fail("Certified Delta_lo <= 0"); end

    base_lo = (BigInt(2) * l4z_hi) // llam_lo
    base_hi = (BigInt(2) * l4z_lo) // llam_hi

    w_kl = BigInt(3) // (BigInt(4) ^ k)
    num_lo = BigInt(2) * l4z_lo + w_kl * delta_lo
    num_hi = BigInt(2) * l4z_hi + w_kl * delta_hi
    if !(num_hi < z0); fail("Expected negative numerator"); end
    new_lo = num_hi // llam_lo
    new_hi = num_lo // llam_hi

    if !(new_hi < claimed_ub); fail("Certified new_hi >= claimed_ub"); end
    if !(claimed_ub < base_lo); fail("claimed_ub does not beat [NW2026-31b] exact base"); end
    if !(base_hi < sota_disp); fail("Base NW calibration mismatch"); end

    dw = require_dict(get_req(root, "derived_witness", "root"), "derived_witness")
    if parse_rat(get_req(dw, "r", "dw"), "dw.r") != r; fail("dw.r mismatch"); end
    if parse_rat(get_req(dw, "q", "dw"), "dw.q") != q; fail("dw.q mismatch"); end
    if parse_rat(get_req(dw, "theta", "dw"), "dw.theta") != theta; fail("dw.theta mismatch"); end
    if parse_rat(get_req(dw, "H", "dw"), "dw.H") != H; fail("dw.H mismatch"); end
    if parse_rat(get_req(dw, "g0", "dw"), "dw.g0") != g0; fail("dw.g0 mismatch"); end
    if parse_rat(get_req(dw, "g1", "dw"), "dw.g1") != g1; fail("dw.g1 mismatch"); end

    audit_stats = (0, 0, 0, 0, 0, 0)
    if run_audit
        o1_3, o2_3, k1_3 = run_covering_audit(3, 40, 314159)
        o1_7, o2_7, k1_7 = run_covering_audit(7, 40, 271828)
        if o1_3 <= 0 || o2_3 <= 0 || k1_3 <= 0 || o1_7 <= 0 || o2_7 <= 0 || k1_7 <= 0
            fail("Covering audit failed to exercise all branches")
        end
        audit_stats = (o1_3, o2_3, k1_3, o1_7, o2_7, k1_7)
    end

    return (
        up_sha = up_sha_actual,
        n_states = n_states,
        delta_lo = delta_lo,
        delta_hi = delta_hi,
        base_lo = base_lo,
        base_hi = base_hi,
        new_lo = new_lo,
        new_hi = new_hi,
        claimed_ub = claimed_ub,
        sota_disp = sota_disp,
        gain_vs_exact_base = base_lo - claimed_ub,
        audit_stats = audit_stats,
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
    expect_reject("NC-01_float_literal", () -> strict_json_loads_str("{\"x\": 0.67744}"))
    expect_reject("NC-02_sci_notation", () -> strict_json_loads_str("{\"x\": 1E-5}"))
    expect_reject("NC-03_nan_token", () -> strict_json_loads_str("{\"x\": NaN}"))
    expect_reject("NC-04_nested_dup_key", () -> strict_json_loads_str("{\"a\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC-05_invalid_unicode", () -> strict_json_loads_str("{\"s\": \"\\uZZZZ\"}"))
    expect_reject("NC-06_lone_surrogate", () -> strict_json_loads_str("{\"s\": \"\\uD800\"}"))
    expect_reject("NC-07_non_ascii_digit", () -> parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", () -> parse_rat("\u00b2/3", "nc08"))

    c = deepcopy(base_cert); c["unconditional"] = true
    expect_reject("NC-09_unconditional_lie", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["upstream_nw2026"]["witness_sha256"] = repeat("0", 64)
    expect_reject("NC-10_forged_witness_pin", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["upstream_nw2026"]["z"] = "1618/10000"
    expect_reject("NC-11_forged_upstream_z", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["redistribution_parameters"]["a"] = BigInt(2); c["redistribution_parameters"]["k"] = BigInt(14)
    expect_reject("NC-12_a_eq_2_g0_fail", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["redistribution_parameters"]["b"] = BigInt(12); c["redistribution_parameters"]["k"] = BigInt(14)
    expect_reject("NC-13_b_lt_2h_minus_1", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["redistribution_parameters"]["k"] = BigInt(14)
    expect_reject("NC-14_k_mismatch", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["redistribution_parameters"]["claimed_ub"] = "677442958690898/1000000000000000"
    expect_reject("NC-15_unjustified_ub", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["redistribution_parameters"]["claimed_ub"] = "677442958697/1000000000000"
    expect_reject("NC-16_no_gain_vs_nw", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["redistribution_parameters"]["claimed_ub"] = BigInt(1)
    expect_reject("NC-17_raw_int_rat", () -> verify_cert_obj(c, false))

    c = deepcopy(base_cert); c["redistribution_parameters"]["h"] = BigInt(10) ^ 40
    expect_reject("NC-18_huge_int_bounds", () -> verify_cert_obj(c, false))

    return 18
end

function main()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c31b_ub_cert.json")
    try
        sha256_self_test()
        raw_bytes = read(cert_path)
        cert_sha = sha256_hex(raw_bytes)
        cert = strict_json_loads(raw_bytes)
        res = verify_cert_obj(cert, true)
        nc_passed = run_negative_controls(cert)
        o1_3, o2_3, k1_3, o1_7, o2_7, k1_7 = res.audit_stats

        println("C_31b UB INDEPENDENT VERIFICATION")
        println("CERT_SHA256: ", cert_sha)
        println("UPSTREAM_PIN_SHA256: ", res.up_sha)
        println("UNCONDITIONAL: false")
        println("COVERING_AUDIT_H3: op1=", o1_3, " op2=", o2_3, " kdiv1=", k1_3, " rejections=0")
        println("COVERING_AUDIT_H7: op1=", o1_7, " op2=", o2_7, " kdiv1=", k1_7, " rejections=0")
        println("DELTA_LO_DEC18: ", format_decimal_trunc(res.delta_lo, 18))
        println("DELTA_HI_DEC18: ", format_decimal_trunc(res.delta_hi, 18))
        println("BASE_NW_LO_DEC18: ", format_decimal_trunc(res.base_lo, 18))
        println("NEW_UB_HI_DEC18: ", format_decimal_trunc(res.new_hi, 18))
        println("CLAIMED_UB: ", numerator(res.claimed_ub), "/", denominator(res.claimed_ub))
        println("GAIN_VS_EXACT_NW_DEC18: ", format_decimal_trunc(res.gain_vs_exact_base, 18))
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
