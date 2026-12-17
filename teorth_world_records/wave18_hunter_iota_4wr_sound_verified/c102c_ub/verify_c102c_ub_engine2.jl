#!/usr/bin/env julia
#=
Engine 2 Independent Zero-Float Pure-Base Verifier for C_102c Upper Bound
(Packing Density of Congruent Regular Dodecahedra in R^3).

Zero external packages, zero using/import, zero Float16/Float32/Float64,
zero BigFloat/setrounding, zero @assert, zero hardcoded OS paths.
Uses ONLY Julia Core/Base BigInt and Rational{BigInt}.

Verifies unconditionally:
    Delta_dod <= 974381575659 / 1000000000000 = 0.974381575659
strictly beating live teorth/optimizationproblems SOTA [NW2026-102c]
    0.974381684617
by -1.08958e-7.
=#

const MAX_INT_BITS = 512
const LIVE_SOTA = BigInt(974381684617) // BigInt(1000000000000)
const PIN_XIA2026B_BASE_SHA256 = "0bd678c9e6095f94f9459fee61d067922a3f10a6770d34c5fbbd6eb15a2f2522"
const EXPECTED_SA = BigInt(7) // BigInt(8)
const EXPECTED_AL = BigInt(49) // BigInt(32)
const EXPECTED_EPS = BigInt(1) // BigInt(500)
const EXPECTED_R_MIN = BigInt(501) // BigInt(250)
const EXPECTED_U_MIN = BigInt(12299049) // BigInt(4000000)
const EXPECTED_SCALE_T = BigInt(3) // BigInt(1)

# ---------------------------------------------------------------------------
# Pure-Base FIPS 180-4 Streaming SHA-256 (zero using/import, zero floats)
# ---------------------------------------------------------------------------
const SHA256_K = (
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
)

mutable struct Sha256Ctx
    h::Vector{UInt32}
    buf::Vector{UInt8}
    buflen::Int
    total_bytes::UInt64
    w::Vector{UInt32}
end

function Sha256Ctx()
    return Sha256Ctx(
        UInt32[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19],
        zeros(UInt8, 64), 0, UInt64(0), zeros(UInt32, 64),
    )
end

@inline rotr32(x::UInt32, n::Int)::UInt32 = (x >> n) | (x << (32 - n))

function sha256_compress!(ctx::Sha256Ctx)
    b = ctx.buf; w = ctx.w
    for i in 1:16
        j = 4 * (i - 1)
        w[i] = (UInt32(b[j + 1]) << 24) | (UInt32(b[j + 2]) << 16) | (UInt32(b[j + 3]) << 8) | UInt32(b[j + 4])
    end
    for i in 17:64
        s0 = rotr32(w[i - 15], 7) ⊻ rotr32(w[i - 15], 18) ⊻ (w[i - 15] >> 3)
        s1 = rotr32(w[i - 2], 17) ⊻ rotr32(w[i - 2], 19) ⊻ (w[i - 2] >> 10)
        w[i] = w[i - 16] + s0 + w[i - 7] + s1
    end
    h = ctx.h
    a, b0, c, d, e, f, g, h0 = h[1], h[2], h[3], h[4], h[5], h[6], h[7], h[8]
    for i in 1:64
        S1 = rotr32(e, 6) ⊻ rotr32(e, 11) ⊻ rotr32(e, 25)
        ch = (e & f) ⊻ ((~e) & g)
        t1 = h0 + S1 + ch + SHA256_K[i] + w[i]
        S0 = rotr32(a, 2) ⊻ rotr32(a, 13) ⊻ rotr32(a, 22)
        maj = (a & b0) ⊻ (a & c) ⊻ (b0 & c)
        t2 = S0 + maj
        h0 = g; g = f; f = e; e = d + t1
        d = c; c = b0; b0 = a; a = t1 + t2
    end
    h[1] += a; h[2] += b0; h[3] += c; h[4] += d
    h[5] += e; h[6] += f;  h[7] += g; h[8] += h0
    return nothing
end

function sha256_update_bytes!(ctx::Sha256Ctx, data::Vector{UInt8})
    for byte in data
        ctx.buflen += 1
        ctx.buf[ctx.buflen] = byte
        ctx.total_bytes += UInt64(1)
        if ctx.buflen == 64
            sha256_compress!(ctx)
            ctx.buflen = 0
        end
    end
    return nothing
end

function sha256_update_str!(ctx::Sha256Ctx, s::String)
    for byte in codeunits(s)
        ctx.buflen += 1
        ctx.buf[ctx.buflen] = byte
        ctx.total_bytes += UInt64(1)
        if ctx.buflen == 64
            sha256_compress!(ctx)
            ctx.buflen = 0
        end
    end
    return nothing
end

function sha256_hexdigest!(ctx::Sha256Ctx)::String
    bit_len = ctx.total_bytes << 3
    ctx.buflen += 1
    ctx.buf[ctx.buflen] = UInt8(0x80)
    if ctx.buflen > 56
        while ctx.buflen < 64
            ctx.buflen += 1; ctx.buf[ctx.buflen] = UInt8(0x00)
        end
        sha256_compress!(ctx)
        ctx.buflen = 0
    end
    while ctx.buflen < 56
        ctx.buflen += 1; ctx.buf[ctx.buflen] = UInt8(0x00)
    end
    for k in 0:7
        ctx.buf[57 + k] = UInt8((bit_len >> (56 - 8 * k)) & 0xff)
    end
    sha256_compress!(ctx)
    ctx.buflen = 0
    hex_chars = "0123456789abcdef"
    out = Vector{UInt8}(undef, 64)
    pos = 1
    for hv in ctx.h
        for sh in 28:-4:0
            out[pos] = codeunit(hex_chars, Int((hv >> sh) & 0x0f) + 1)
            pos += 1
        end
    end
    return String(out)
end

function sha256_hex_bytes(data::Vector{UInt8})::String
    ctx = Sha256Ctx()
    sha256_update_bytes!(ctx, data)
    return sha256_hexdigest!(ctx)
end

function sha256_hex_str(s::String)::String
    ctx = Sha256Ctx()
    sha256_update_str!(ctx, s)
    return sha256_hexdigest!(ctx)
end

struct CertRejectError <: Exception
    msg::String
end

@inline function req(cond::Bool, msg::String)
    cond || throw(CertRejectError(msg))
    return nothing
end

# ---------------------------------------------------------------------------
# Strict Zero-Float, Zero-Duplicate-Key Recursive-Descent JSON Parser
# ---------------------------------------------------------------------------
mutable struct JsonScanner
    s::String
    pos::Int
    len::Int
end

function skip_ws!(sc::JsonScanner)
    while sc.pos <= sc.len
        c = sc.s[sc.pos]
        if c == ' ' || c == '\t' || c == '\r' || c == '\n'
            sc.pos = nextind(sc.s, sc.pos)
        else
            break
        end
    end
end

function parse_json_string!(sc::JsonScanner)::String
    req(sc.pos <= sc.len && sc.s[sc.pos] == '"', "expected string quote")
    sc.pos = nextind(sc.s, sc.pos)
    buf = IOBuffer()
    while sc.pos <= sc.len
        c = sc.s[sc.pos]
        if c == '"'
            sc.pos = nextind(sc.s, sc.pos)
            return String(take!(buf))
        elseif c == '\\'
            sc.pos = nextind(sc.s, sc.pos)
            req(sc.pos <= sc.len, "unterminated escape in JSON string")
            esc = sc.s[sc.pos]
            sc.pos = nextind(sc.s, sc.pos)
            if esc == '"' || esc == '\\' || esc == '/'
                write(buf, esc)
            elseif esc == 'b'
                write(buf, '\b')
            elseif esc == 'f'
                write(buf, '\f')
            elseif esc == 'n'
                write(buf, '\n')
            elseif esc == 'r'
                write(buf, '\r')
            elseif esc == 't'
                write(buf, '\t')
            elseif esc == 'u'
                hex_chars = UInt8[]
                for _ in 1:4
                    req(sc.pos <= sc.len, "short \\u escape")
                    h = sc.s[sc.pos]
                    req(isascii(h), "non-ASCII in \\u escape")
                    push!(hex_chars, UInt8(h))
                    sc.pos = nextind(sc.s, sc.pos)
                end
                hex_str = String(hex_chars)
                parsed = tryparse(UInt32, hex_str; base=16)
                req(parsed !== nothing, "invalid hex in \\u escape: " * hex_str)
                code = parsed::UInt32
                req(!(UInt32(0xD800) <= code <= UInt32(0xDFFF)), "lone UTF-16 surrogate in \\u escape")
                write(buf, Char(code))
            else
                throw(CertRejectError("invalid escape char in JSON string"))
            end
        else
            req(UInt32(c) >= UInt32(0x20), "unescaped control char in JSON string")
            write(buf, c)
            sc.pos = nextind(sc.s, sc.pos)
        end
    end
    throw(CertRejectError("unterminated JSON string"))
end

function parse_json_int!(sc::JsonScanner)::BigInt
    start_pos = sc.pos
    if sc.pos <= sc.len && sc.s[sc.pos] == '-'
        sc.pos = nextind(sc.s, sc.pos)
    end
    digit_start = sc.pos
    req(sc.pos <= sc.len && '0' <= sc.s[sc.pos] <= '9', "expected digit in JSON integer")
    if sc.s[sc.pos] == '0'
        sc.pos = nextind(sc.s, sc.pos)
        if sc.pos <= sc.len && '0' <= sc.s[sc.pos] <= '9'
            throw(CertRejectError("leading zero in JSON number"))
        end
    else
        while sc.pos <= sc.len && '0' <= sc.s[sc.pos] <= '9'
            sc.pos = nextind(sc.s, sc.pos)
        end
    end
    if sc.pos <= sc.len
        nxt = sc.s[sc.pos]
        if nxt == '.' || nxt == 'e' || nxt == 'E'
            throw(CertRejectError("JSON float/scientific literal forbidden"))
        end
    end
    tok = sc.s[start_pos:prevind(sc.s, sc.pos)]
    req(!isempty(tok) && digit_start <= prevind(sc.s, sc.pos), "empty integer token")
    v = tryparse(BigInt, tok)
    req(v !== nothing, "invalid BigInt token")
    return v::BigInt
end

function match_literal!(sc::JsonScanner, lit::String)::Bool
    p = sc.pos
    for ch in lit
        if p > sc.len || sc.s[p] != ch
            return false
        end
        p = nextind(sc.s, p)
    end
    sc.pos = p
    return true
end

function parse_json_value!(sc::JsonScanner)::Any
    skip_ws!(sc)
    req(sc.pos <= sc.len, "unexpected EOF in JSON")
    c = sc.s[sc.pos]
    if c == '{'
        sc.pos = nextind(sc.s, sc.pos)
        obj = Dict{String, Any}()
        skip_ws!(sc)
        if sc.pos <= sc.len && sc.s[sc.pos] == '}'
            sc.pos = nextind(sc.s, sc.pos)
            return obj
        end
        while true
            skip_ws!(sc)
            k = parse_json_string!(sc)
            req(!haskey(obj, k), "Duplicate JSON key forbidden: " * k)
            skip_ws!(sc)
            req(sc.pos <= sc.len && sc.s[sc.pos] == ':', "expected ':' in JSON object")
            sc.pos = nextind(sc.s, sc.pos)
            obj[k] = parse_json_value!(sc)
            skip_ws!(sc)
            req(sc.pos <= sc.len, "unterminated JSON object")
            sep = sc.s[sc.pos]
            if sep == '}'
                sc.pos = nextind(sc.s, sc.pos)
                return obj
            elseif sep == ','
                sc.pos = nextind(sc.s, sc.pos)
            else
                throw(CertRejectError("expected ',' or '}' in JSON object"))
            end
        end
    elseif c == '['
        sc.pos = nextind(sc.s, sc.pos)
        arr = Any[]
        skip_ws!(sc)
        if sc.pos <= sc.len && sc.s[sc.pos] == ']'
            sc.pos = nextind(sc.s, sc.pos)
            return arr
        end
        while true
            push!(arr, parse_json_value!(sc))
            skip_ws!(sc)
            req(sc.pos <= sc.len, "unterminated JSON array")
            sep = sc.s[sc.pos]
            if sep == ']'
                sc.pos = nextind(sc.s, sc.pos)
                return arr
            elseif sep == ','
                sc.pos = nextind(sc.s, sc.pos)
            else
                throw(CertRejectError("expected ',' or ']' in JSON array"))
            end
        end
    elseif c == '"'
        return parse_json_string!(sc)
    elseif c == '-' || ('0' <= c <= '9')
        return parse_json_int!(sc)
    elseif c == 't' && match_literal!(sc, "true")
        return true
    elseif c == 'f' && match_literal!(sc, "false")
        return false
    elseif c == 'n' && match_literal!(sc, "null")
        return nothing
    else
        throw(CertRejectError("unexpected JSON token starting with: " * string(c)))
    end
end

function parse_strict_json(raw_text::String)::Dict{String, Any}
    sc = JsonScanner(raw_text, firstindex(raw_text), lastindex(raw_text))
    val = parse_json_value!(sc)
    skip_ws!(sc)
    req(sc.pos > sc.len, "trailing content after JSON root")
    req(val isa Dict{String, Any}, "Top-level JSON must be an object")
    return val::Dict{String, Any}
end

function bit_len_bigint(v::BigInt)::Int
    a = abs(v)
    return a == 0 ? 0 : ndigits(a; base=2)
end

function parse_int_str(val::Any, label::String)::BigInt
    req(val isa String, label * ": must be integer string")
    s = strip(val::String)
    req(!isempty(s), label * ": empty integer string")
    idx = firstindex(s)
    if s[idx] == '-'
        idx = nextind(s, idx)
        req(idx <= lastindex(s), label * ": bare minus sign")
    end
    p = idx
    while p <= lastindex(s)
        ch = s[p]
        req(isascii(ch) && ('0' <= ch <= '9'), label * ": invalid ASCII integer")
        p = nextind(s, p)
    end
    v = tryparse(BigInt, s)
    req(v !== nothing, label * ": failed BigInt parse")
    bv = v::BigInt
    req(bit_len_bigint(bv) <= MAX_INT_BITS, label * ": exceeds bit cap")
    return bv
end

function parse_exact_int(val::Any, label::String)::BigInt
    req(val isa BigInt, label * ": must be JSON integer")
    bv = val::BigInt
    req(bit_len_bigint(bv) <= MAX_INT_BITS, label * ": exceeds bit cap")
    return bv
end

function parse_exact_rat(val::Any, label::String)::Rational{BigInt}
    req(val isa String, label * ": must be rational string")
    s = String(strip(val::String))
    req(!isempty(s), label * ": empty rational string")
    for ch in s
        req(ch != '.' && ch != 'e' && ch != 'E' && ch != ' ' && ch != '\t' && ch != '\n' && ch != '\r' && ch != '+',
            label * ": forbidden char in rational")
    end
    if occursin('/', s)
        parts = split(s, '/')
        req(length(parts) == 2, label * ": malformed fraction")
        num = parse_int_str(String(parts[1]), label * ".num")
        den = parse_int_str(String(parts[2]), label * ".den")
        req(den > 0, label * ": denominator must be > 0")
        return num // den
    end
    return parse_int_str(s, label) // BigInt(1)
end

function frac_to_dec_ceil(q::Rational{BigInt}, digits::Int)::String
    scale = BigInt(10)^digits
    n = numerator(q) * scale
    d = denominator(q)
    c = cld(n, d)
    neg = c < 0
    if neg
        c = -c
    end
    whole, frac = divrem(c, scale)
    sign = neg ? "-" : ""
    fstr = string(frac)
    if length(fstr) < digits
        fstr = repeat("0", digits - length(fstr)) * fstr
    end
    return sign * string(whole) * "." * fstr
end

function frac_to_dec_floor(q::Rational{BigInt}, digits::Int)::String
    scale = BigInt(10)^digits
    v = fld(numerator(q) * scale, denominator(q))
    neg = v < 0
    if neg
        v = -v
    end
    whole, frac = divrem(v, scale)
    sign = neg ? "-" : ""
    fstr = string(frac)
    if length(fstr) < digits
        fstr = repeat("0", digits - length(fstr)) * fstr
    end
    return sign * string(whole) * "." * fstr
end

function fmt_rat(q::Rational{BigInt})::String
    return denominator(q) == 1 ? string(numerator(q)) : string(numerator(q)) * "/" * string(denominator(q))
end

# ---------------------------------------------------------------------------
# Pure-Integer Combinatorics, Machin Pi, Exact Rational LDL^T & Stein Algebra
# ---------------------------------------------------------------------------
function fact_exact(n::Int)::BigInt
    r = BigInt(1)
    for k in 2:n
        r *= BigInt(k)
    end
    return r
end

function comb_exact(n::Int, k::Int)::BigInt
    if k < 0 || k > n
        return BigInt(0)
    end
    kk = k > n - k ? n - k : k
    num = BigInt(1)
    den = BigInt(1)
    for i in 1:kk
        num *= BigInt(n - kk + i)
        den *= BigInt(i)
    end
    return div(num, den)
end

function double_fact(n::Int)::BigInt
    r = BigInt(1)
    x = n
    while x > 1
        r *= BigInt(x)
        x -= 2
    end
    return r
end

function machin_pi_lo()::Rational{BigInt}
    function atan_bounds(m::Int, terms::Int)
        acc = BigInt(0) // BigInt(1)
        bm = BigInt(m)
        m2 = bm * bm
        pm = bm
        for k in 0:(terms - 1)
            t = BigInt(1) // (BigInt(2 * k + 1) * pm)
            acc = (k & 1) == 0 ? acc + t : acc - t
            pm *= m2
        end
        nxt = BigInt(1) // (BigInt(2 * terms + 1) * pm)
        if (terms & 1) == 0
            return acc, acc + nxt
        end
        return acc - nxt, acc
    end
    a5_lo, _ = atan_bounds(5, 22)
    _, a239_hi = atan_bounds(239, 10)
    return BigInt(16) * a5_lo - BigInt(4) * a239_hi
end

function add_d!(d::Dict{K, Rational{BigInt}}, k::K, v::Rational{BigInt}) where K
    if v == 0
        return
    end
    nv = get(d, k, BigInt(0) // BigInt(1)) + v
    if nv == 0
        delete!(d, k)
    else
        d[k] = nv
    end
end

function exact_rational_ldlt(M::Vector{Vector{Rational{BigInt}}}, label::String)::Vector{Rational{BigInt}}
    n = length(M)
    req(n >= 1, label * ": empty matrix")
    for i in 1:n
        req(length(M[i]) == n, label * ": non-square matrix")
        for j in (i + 1):n
            req(M[i][j] == M[j][i], label * ": matrix not symmetric")
        end
    end
    z = BigInt(0) // BigInt(1)
    o = BigInt(1) // BigInt(1)
    L = [[i == j ? o : z for j in 1:n] for i in 1:n]
    D = [z for _ in 1:n]
    for j in 1:n
        s = M[j][j]
        for k in 1:(j - 1)
            s -= L[j][k] * L[j][k] * D[k]
        end
        req(s > 0, label * ": non-positive LDL^T pivot at index " * string(j - 1))
        D[j] = s
        for i in (j + 1):n
            acc = M[i][j]
            for k in 1:(j - 1)
                acc -= L[i][k] * L[j][k] * D[k]
            end
            L[i][j] = acc / D[j]
        end
    end
    for i in 1:n
        for j in 1:n
            rec = z
            for k in 1:n
                rec += L[i][k] * D[k] * L[j][k]
            end
            req(rec == M[i][j], label * ": LDL^T reconstruction mismatch")
        end
    end
    return D
end

const StateKey = NTuple{8, Int}
const OutKey = NTuple{4, Int}

function poly1d_F(m::Int)::Dict{Int, Rational{BigInt}}
    out = Dict{Int, Rational{BigInt}}()
    for k in 0:div(m, 2)
        out[m - 2 * k] = (comb_exact(m, 2 * k) * double_fact(2 * k - 1)) // (BigInt(1) << k)
    end
    return out
end

function poly1d_deriv(P::Dict{Int, Rational{BigInt}}, d::Int)::Dict{Int, Rational{BigInt}}
    cur = copy(P)
    for _ in 1:d
        nxt = Dict{Int, Rational{BigInt}}()
        for (p, v) in cur
            if p > 0
                nxt[p - 1] = v * (BigInt(p) // BigInt(1))
            end
        end
        cur = nxt
    end
    return cur
end

function stein_reduce(init_st::Dict{StateKey, Rational{BigInt}})::Dict{OutKey, Rational{BigInt}}
    st = copy(init_st)
    while true
        nxt = Dict{StateKey, Rational{BigInt}}()
        ch = false
        for ((ks, p, q, d, atu, bt2, mm, nn), v) in st
            if atu > 0
                ch = true
                if atu >= 2
                    add_d!(nxt, (ks + 1, p, q, d, atu - 2, bt2, mm, nn), (BigInt(atu - 1) // BigInt(2)) * v)
                end
                if bt2 >= 1
                    add_d!(nxt, (ks, p, q, d, atu, bt2 - 1, mm, nn), (BigInt(bt2) // BigInt(1)) * v)
                end
                if mm >= 1
                    add_d!(nxt, (ks, p + 1, q, d, atu - 1, bt2, mm - 1, nn), (BigInt(mm) // BigInt(2)) * v)
                end
                if nn >= 1
                    add_d!(nxt, (ks, p, q + 1, d, atu - 1, bt2, mm, nn - 1), (BigInt(-nn) // BigInt(2)) * v)
                end
            elseif bt2 > 0
                ch = true
                add_d!(nxt, (ks, p, q, d, 0, bt2 - 1, mm, nn), (BigInt(3 + 2 * (bt2 - 1) + mm + nn) // BigInt(2)) * v)
                if mm >= 1
                    add_d!(nxt, (ks, p + 1, q, d, 0, bt2 - 1, mm - 1, nn), (BigInt(-mm) // BigInt(2)) * v)
                end
                if nn >= 1
                    add_d!(nxt, (ks, p, q + 1, d, 0, bt2 - 1, mm, nn - 1), (BigInt(-nn) // BigInt(2)) * v)
                end
            else
                add_d!(nxt, (ks, p, q, d, 0, 0, mm, nn), v)
            end
        end
        st = nxt
        if !ch
            break
        end
    end
    out = Dict{OutKey, Rational{BigInt}}()
    for ((ks, p0, q0, d0, _, _, mm, nn), v) in st
        Fm = poly1d_F(mm)
        Fn = poly1d_F(nn)
        mmin = mm < nn ? mm : nn
        for dd in 0:mmin
            fac = BigInt(1) // ((BigInt(1) << dd) * fact_exact(dd))
            for (pm, vpm) in poly1d_deriv(Fm, dd)
                for (qn, vqn) in poly1d_deriv(Fn, dd)
                    add_d!(out, (ks, p0 + pm, q0 + qn, d0 + dd), v * fac * vpm * vqn)
                end
            end
        end
    end
    return out
end

function mul_r2_factors(st0::Dict{StateKey, Rational{BigInt}}, a_pow::Int, b_pow::Int)::Dict{StateKey, Rational{BigInt}}
    st = copy(st0)
    two = BigInt(2) // BigInt(1)
    mtwo = BigInt(-2) // BigInt(1)
    for _ in 1:a_pow
        nxt = Dict{StateKey, Rational{BigInt}}()
        for ((ks, p, q, d, atu, bt2, mm, nn), v) in st
            add_d!(nxt, (ks + 1, p, q, d, atu, bt2, mm, nn), v)
            add_d!(nxt, (ks, p, q, d, atu + 1, bt2, mm, nn), two * v)
            add_d!(nxt, (ks, p, q, d, atu, bt2 + 1, mm, nn), v)
        end
        st = nxt
    end
    for _ in 1:b_pow
        nxt = Dict{StateKey, Rational{BigInt}}()
        for ((ks, p, q, d, atu, bt2, mm, nn), v) in st
            add_d!(nxt, (ks + 1, p, q, d, atu, bt2, mm, nn), v)
            add_d!(nxt, (ks, p, q, d, atu + 1, bt2, mm, nn), mtwo * v)
            add_d!(nxt, (ks, p, q, d, atu, bt2 + 1, mm, nn), v)
        end
        st = nxt
    end
    return st
end

function contract_ih_s0(a1::Int, m1::Int, a2::Int, m2::Int)::Dict{OutKey, Rational{BigInt}}
    init = Dict{StateKey, Rational{BigInt}}((0, 0, 0, 0, 0, 0, m1, m2) => BigInt(1) // BigInt(1))
    red = stein_reduce(mul_r2_factors(init, a1, a2))
    fac = (m1 == 0 ? (BigInt(1) // BigInt(6)) : (BigInt(1) // BigInt(1))) *
          (m2 == 0 ? (BigInt(1) // BigInt(6)) : (BigInt(1) // BigInt(1)))
    out = Dict{OutKey, Rational{BigInt}}()
    for (k, v) in red
        out[k] = v * fac
    end
    return out
end

function contract_ih_s1(sp1::Tuple{String, Int, Int}, sp2::Tuple{String, Int, Int})::Dict{OutKey, Rational{BigInt}}
    t1, a1, m1 = sp1
    t2, a2, m2 = sp2
    st = Dict{StateKey, Rational{BigInt}}()
    o = BigInt(1) // BigInt(1)
    if t1 == "g" && t2 == "g"
        st[(0, 0, 0, 1, 0, 0, m1, m2)] = o
    elseif t1 == "eg1" && t2 == "eg1"
        st[(0, 0, 0, 0, 0, 1, m1, m2)] = o
        st[(1, 0, 0, 0, 0, 0, m1, m2)] = -o
    elseif t1 == "eg1" && t2 == "g"
        st[(0, 0, 0, 0, 0, 0, m1, m2 + 1)] = o
        st[(0, 0, 1, 0, 0, 0, m1, m2)] = BigInt(-2) // BigInt(1)
    else
        st[(0, 0, 0, 0, 0, 0, m1 + 1, m2)] = o
        st[(0, 1, 0, 0, 0, 0, m1, m2)] = BigInt(-2) // BigInt(1)
    end
    return stein_reduce(mul_r2_factors(st, a1, a2))
end

function contract_s5_rad_exact(a1::Int, a2::Int)::Dict{OutKey, Rational{BigInt}}
    st = Dict{StateKey, Rational{BigInt}}()
    add_d!(st, (0, 0, 0, 5, 0, 0, 1, 1), BigInt(175) // BigInt(64))
    add_d!(st, (0, 0, 0, 0, 0, 1, 0, 0), (BigInt(-75) // BigInt(16)) / (BigInt(36) // BigInt(1)))
    add_d!(st, (1, 0, 0, 0, 0, 0, 0, 0), (BigInt(75) // BigInt(16)) / (BigInt(36) // BigInt(1)))
    return stein_reduce(mul_r2_factors(st, a1, a2))
end

function eval_gram_from_stein(Tdict::Dict{OutKey, Rational{BigInt}})::Rational{BigInt}
    acc = BigInt(0) // BigInt(1)
    for ((ks, p, q, d), c) in Tdict
        if ks == 0 && p == 0 && q == 0
            req((d & 1) == 0, "Odd d in Gram evaluation")
            fac = d == 0 ? (BigInt(36) // BigInt(1)) : ((BigInt(6) // BigInt(1)) + (BigInt(30) // (BigInt(5)^div(d, 2))))
            acc += c * fac
        end
    end
    return acc
end

function eval_v0_exact(a::Int, m::Int)::Rational{BigInt}
    acc = BigInt(0) // BigInt(1)
    fa = fact_exact(a)
    for i in 0:a
        for j in 0:(a - i)
            k = a - i - j
            mc = div(fa, fact_exact(i) * fact_exact(j) * fact_exact(k))
            acc += (mc * double_fact(2 * i + m - 1) * double_fact(2 * j - 1) * double_fact(2 * k - 1)) // BigInt(1)
        end
    end
    return acc * (m == 0 ? (BigInt(1) // BigInt(1)) : (BigInt(6) // BigInt(1)))
end

function fold_ih_entry(Tdict::Dict{OutKey, Rational{BigInt}})::Dict{Tuple{Any, Int}, Rational{BigInt}}
    out = Dict{Tuple{Any, Int}, Rational{BigInt}}()
    function expand_single(p::Int)
        if p == 0
            return [("1", 0, BigInt(6) // BigInt(1))]
        elseif p == 2
            return [("1", 1, BigInt(2) // BigInt(1))]
        elseif p == 4
            return [("1", 2, BigInt(6) // BigInt(5))]
        elseif p == 6
            return [("I6", 0, BigInt(1) // BigInt(1))]
        elseif p == 8
            return [("I6", 1, BigInt(28) // BigInt(15)), ("1", 4, BigInt(-14) // BigInt(15))]
        elseif p == 10
            return [("I10", 0, BigInt(1) // BigInt(1))]
        end
        throw(CertRejectError("Unexpected harmonic power p=" * string(p)))
    end
    half = BigInt(1) // BigInt(2)
    function add_single!(p::Int, ks::Int, c::Rational{BigInt})
        for (tp, es, cc) in expand_single(p)
            v = c * cc
            if tp == "1"
                add_d!(out, ("RAD", ks + es), v)
            elseif tp == "I6"
                add_d!(out, ("AI6", ks + es + 3), half * v)
            elseif tp == "I10"
                add_d!(out, ("BI10", ks + es + 5), half * v)
            end
        end
    end
    for ((ks, p, q, d), c) in Tdict
        if c == 0
            continue
        end
        if d == 0
            for (tu, esu, cu) in expand_single(p)
                for (tv, esv, cv) in expand_single(q)
                    v = c * cu * cv
                    kt = ks + esu + esv
                    if tu == "1" && tv == "1"
                        add_d!(out, ("RAD", kt), v)
                    elseif (tu == "1" && tv == "I6") || (tu == "I6" && tv == "1")
                        add_d!(out, ("AI6", kt + 3), half * v)
                    elseif (tu == "1" && tv == "I10") || (tu == "I10" && tv == "1")
                        add_d!(out, ("BI10", kt + 5), half * v)
                    elseif tu == "I6" && tv == "I6"
                        add_d!(out, ("P66", kt + 6), v)
                    elseif (tu == "I6" && tv == "I10") || (tu == "I10" && tv == "I6")
                        add_d!(out, ("P610", kt + 8), half * v)
                    elseif tu == "I10" && tv == "I10"
                        add_d!(out, ("P1010", kt + 10), v)
                    end
                end
            end
        elseif d == 1 && (p == 1 || q == 1)
            if p == 1 && q == 1
                add_d!(out, ("RAD", ks + 1), (BigInt(-4) // BigInt(1)) * c)
            elseif p == 1
                add_single!(q + 1, ks, (BigInt(-2) // BigInt(1)) * c)
            else
                add_single!(p + 1, ks, (BigInt(-2) // BigInt(1)) * c)
            end
        elseif d == 2 && (p == 0 || q == 0)
            if p == 0 && q == 0
                add_d!(out, ("RAD", ks), (BigInt(12) // BigInt(1)) * c)
            elseif p == 0
                add_single!(q, ks, (BigInt(2) // BigInt(1)) * c)
            else
                add_single!(p, ks, (BigInt(2) // BigInt(1)) * c)
            end
        elseif d == 4 && (p == 0 || q == 0)
            if p == 0 && q == 0
                add_d!(out, ("RAD", ks), (BigInt(36) // BigInt(5)) * c)
            elseif p == 0
                add_single!(q, ks, (BigInt(6) // BigInt(5)) * c)
            else
                add_single!(p, ks, (BigInt(6) // BigInt(5)) * c)
            end
        else
            a = p < q ? p : q
            b = p < q ? q : p
            add_d!(out, (("S", a, b, d), ks + div(p + q, 2)), a == b ? c : half * c)
        end
    end
    return out
end

function poly_mul_Q(a::Vector{Rational{BigInt}}, b::Vector{Rational{BigInt}})::Vector{Rational{BigInt}}
    out = [BigInt(0) // BigInt(1) for _ in 1:(length(a) + length(b) - 1)]
    for i in 1:length(a)
        for j in 1:length(b)
            out[i + j - 1] += a[i] * b[j]
        end
    end
    return out
end

function parse_int_matrix_str(raw::Any, rows::Int, cols::Int, label::String)::Vector{Vector{BigInt}}
    req(raw isa Vector{Any} && length(raw) == rows, label * ": bad row count")
    out = Vector{Vector{BigInt}}(undef, rows)
    for i in 1:rows
        r = raw[i]
        req(r isa Vector{Any} && length(r) == cols, label * ": bad col count")
        out[i] = [parse_int_str(r[j], label) for j in 1:cols]
    end
    return out
end

function parse_rat_matrix_str(raw::Any, rows::Int, cols::Int, label::String)::Vector{Vector{Rational{BigInt}}}
    req(raw isa Vector{Any} && length(raw) == rows, label * ": bad row count")
    out = Vector{Vector{Rational{BigInt}}}(undef, rows)
    for i in 1:rows
        r = raw[i]
        req(r isa Vector{Any} && length(r) == cols, label * ": bad col count")
        out[i] = [parse_exact_rat(r[j], label) for j in 1:cols]
    end
    return out
end

function build_base_pin(den::BigInt, s0, s1, s5, w0, w1, w5)::String
    ctx = Sha256Ctx()
    sha256_update_str!(ctx, "XIA2026B_DOD_S28_S5_V1:DEN=" * string(den) * "\n")
    sha256_update_str!(ctx, "S0:" * join([string(x[1]) * "," * string(x[2]) for x in s0], ";") * "\n")
    sha256_update_str!(ctx, "S1:" * join([x[1] * "," * string(x[2]) * "," * string(x[3]) for x in s1], ";") * "\n")
    sha256_update_str!(ctx, "S5:" * join([string(x) for x in s5], ",") * "\n")
    for (tag, M) in (("W0", w0), ("W1", w1), ("W5", w5))
        for row in M
            sha256_update_str!(ctx, tag * ":" * join([string(x) for x in row], ",") * "\n")
        end
    end
    return sha256_hexdigest!(ctx)
end

function verify_cert_dict(cert::Dict{String, Any}, precomp=nothing)
    req(get(cert, "schema_version", nothing) == "c102c_dodecahedron_ub_v1", "Unexpected schema_version")
    req(get(cert, "constant_id", nothing) == "102c", "Unexpected constant_id")
    req(get(cert, "side", nothing) == "upper_bound", "Unexpected side")

    prov = get(cert, "provenance", nothing)
    req(prov isa Dict{String, Any}, "provenance must be object")
    req(get(prov, "upstream_base_matrices_pin_sha256", nothing) == PIN_XIA2026B_BASE_SHA256, "provenance pin mismatch")

    geom = get(cert, "geometry", nothing)
    req(geom isa Dict{String, Any}, "geometry must be object")
    sa_Q = parse_exact_rat(get(geom, "sa", nothing), "geometry.sa")
    al_Q = parse_exact_rat(get(geom, "al", nothing), "geometry.al")
    eps_Q = parse_exact_rat(get(geom, "eps_cert", nothing), "geometry.eps_cert")
    r_min_Q = parse_exact_rat(get(geom, "r_min", nothing), "geometry.r_min")
    u_min_Q = parse_exact_rat(get(geom, "u_min", nothing), "geometry.u_min")
    scale_t_Q = parse_exact_rat(get(geom, "sos_shift_scale", nothing), "geometry.sos_shift_scale")
    V_hi_Q = parse_exact_rat(get(geom, "V_hi_Q", nothing), "geometry.V_hi_Q")
    pi32_lo_Q = parse_exact_rat(get(geom, "pi32_lo_Q", nothing), "geometry.pi32_lo_Q")

    one_r = BigInt(1) // BigInt(1)
    req(sa_Q == EXPECTED_SA && al_Q == EXPECTED_AL && eps_Q == EXPECTED_EPS, "Geometry sa/al/eps mismatch")
    req(r_min_Q == BigInt(2) * (one_r + eps_Q) && r_min_Q == EXPECTED_R_MIN, "r_min mismatch")
    req(u_min_Q == (sa_Q * sa_Q) * (r_min_Q * r_min_Q) && u_min_Q == EXPECTED_U_MIN, "u_min mismatch")
    req(scale_t_Q == EXPECTED_SCALE_T, "sos_shift_scale mismatch")

    diff_v = (BigInt(13000) // BigInt(1)) - V_hi_Q * V_hi_Q
    req(V_hi_Q > 0 && diff_v > 0 && ((BigInt(5) * BigInt(5800) * BigInt(5800)) // BigInt(1) > diff_v * diff_v),
        "V_hi_Q does not upper-bound V_dod")

    pi_lo = machin_pi_lo()
    req(pi32_lo_Q > 0 && pi32_lo_Q * pi32_lo_Q < pi_lo * pi_lo * pi_lo, "pi32_lo_Q does not lower-bound pi^(3/2)")

    DEN = parse_int_str(get(cert, "base_den", nothing), "base_den")
    req(DEN > 0, "base_den must be > 0")

    function parse_bounded_int(val::Any, lo::Int, hi::Int, label::String)::Int
        bv = parse_exact_int(val, label)
        req(BigInt(lo) <= bv <= BigInt(hi), label * ": integer out of allowed range")
        return Int(bv)
    end

    s0_raw = get(cert, "S0_sp", nothing)
    req(s0_raw isa Vector{Any} && length(s0_raw) == 9, "S0_sp must have length 9")
    S0_sp = Tuple{Int, Int}[]
    for item in s0_raw
        req(item isa Vector{Any} && length(item) == 2, "S0_sp item invalid")
        push!(S0_sp, (parse_bounded_int(item[1], 0, 64, "S0_sp"), parse_bounded_int(item[2], 0, 64, "S0_sp")))
    end

    s1_raw = get(cert, "S1_sp", nothing)
    req(s1_raw isa Vector{Any} && length(s1_raw) == 13, "S1_sp must have length 13")
    S1_sp = Tuple{String, Int, Int}[]
    for item in s1_raw
        req(item isa Vector{Any} && length(item) == 3, "S1_sp item invalid")
        req(item[1] isa String && (item[1] == "g" || item[1] == "eg1"), "S1_sp tag invalid")
        push!(S1_sp, (item[1]::String, parse_bounded_int(item[2], 0, 64, "S1_sp"), parse_bounded_int(item[3], 0, 64, "S1_sp")))
    end

    s5_raw = get(cert, "S5_sp", nothing)
    req(s5_raw isa Vector{Any} && length(s5_raw) == 6, "S5_sp must have length 6")
    S5_sp = [parse_bounded_int(v, 0, 64, "S5_sp") for v in s5_raw]

    W0_base_int = parse_int_matrix_str(get(cert, "W0_base_int", nothing), 9, 9, "W0_base_int")
    W1_int = parse_int_matrix_str(get(cert, "W1_int", nothing), 13, 13, "W1_int")
    W5_int = parse_int_matrix_str(get(cert, "W5_int", nothing), 6, 6, "W5_int")

    base_pin = build_base_pin(DEN, S0_sp, S1_sp, S5_sp, W0_base_int, W1_int, W5_int)
    req(base_pin == PIN_XIA2026B_BASE_SHA256, "MIT [Xia2026b] base matrices SHA-256 pin mismatch")

    for i in 1:6
        req(S0_sp[i] == (i - 1, 0), "S0_sp radial index mismatch")
    end

    dW_RR_Q = parse_rat_matrix_str(get(cert, "dW_RR_Q", nothing), 6, 6, "dW_RR_Q")
    for i in 1:6
        for j in (i + 1):6
            req(dW_RR_Q[i][j] == dW_RR_Q[j][i], "dW_RR_Q not symmetric")
        end
    end

    Q0_den = parse_int_str(get(cert, "Q0_den", nothing), "Q0_den")
    Q1_den = parse_int_str(get(cert, "Q1_den", nothing), "Q1_den")
    req(Q0_den > 0 && Q1_den > 0, "Q0_den/Q1_den must be > 0")
    Q0_int = parse_int_matrix_str(get(cert, "Q0_int", nothing), 6, 6, "Q0_int")
    Q1_int = parse_int_matrix_str(get(cert, "Q1_int", nothing), 5, 5, "Q1_int")
    Q0_Q = [[Q0_int[i][j] // Q0_den for j in 1:6] for i in 1:6]
    Q1_Q = [[Q1_int[i][j] // Q1_den for j in 1:5] for i in 1:5]

    W0_base_Q = [[W0_base_int[i][j] // DEN for j in 1:9] for i in 1:9]
    W1_Q = [[W1_int[i][j] // DEN for j in 1:13] for i in 1:13]
    W5_Q = [[W5_int[i][j] // DEN for j in 1:6] for i in 1:6]
    zero_r = BigInt(0) // BigInt(1)
    W0_new_Q = [[W0_base_Q[i][j] + ((i <= 6 && j <= 6) ? dW_RR_Q[i][j] : zero_r) for j in 1:9] for i in 1:9]

    D_w0 = exact_rational_ldlt(W0_new_Q, "W0_new")
    D_w1 = exact_rational_ldlt(W1_Q, "W1")
    D_w5 = exact_rational_ldlt(W5_Q, "W5")
    D_q0 = exact_rational_ldlt(Q0_Q, "Q0_sos")
    D_q1 = exact_rational_ldlt(Q1_Q, "Q1_sos")

    if precomp === nothing
        T0_Q = [[contract_ih_s0(S0_sp[i][1], S0_sp[i][2], S0_sp[j][1], S0_sp[j][2]) for j in 1:9] for i in 1:9]
        T1_Q = [[contract_ih_s1(S1_sp[i], S1_sp[j]) for j in 1:13] for i in 1:13]
        T5_Q = [[contract_s5_rad_exact(S5_sp[i], S5_sp[j]) for j in 1:6] for i in 1:6]
        G0_Q = [[eval_gram_from_stein(T0_Q[i][j]) for j in 1:9] for i in 1:9]
        G1_Q = [[eval_gram_from_stein(T1_Q[i][j]) for j in 1:13] for i in 1:13]
        G5_Q = [[eval_gram_from_stein(T5_Q[i][j]) for j in 1:6] for i in 1:6]
        v0_Q = [eval_v0_exact(x[1], x[2]) for x in S0_sp]
        F0_RR = [[fold_ih_entry(T0_Q[i][j]) for j in 1:6] for i in 1:6]
        precomp = (G0_Q, G1_Q, G5_Q, v0_Q, F0_RR)
    end
    G0_Q, G1_Q, G5_Q, v0_Q, F0_RR = precomp

    folded_delta = Dict{Tuple{Any, Int}, Rational{BigInt}}()
    for i in 1:6
        for j in 1:6
            w = dW_RR_Q[i][j]
            if w != 0
                for (k, v) in F0_RR[i][j]
                    add_d!(folded_delta, k, w * v)
                end
            end
        end
    end

    for (k, _) in folded_delta
        req(k[1] == "RAD", "Non-radial leak in perturbation")
    end

    T_pow_Q = Vector{Vector{Rational{BigInt}}}(undef, 6)
    T_pow_Q[1] = Rational{BigInt}[one_r]
    lin_t_Q = Rational{BigInt}[-u_min_Q / scale_t_Q, one_r / scale_t_Q]
    for deg in 2:6
        T_pow_Q[deg] = poly_mul_Q(T_pow_Q[deg - 1], lin_t_Q)
    end
    lin_u_Q = Rational{BigInt}[-u_min_Q, one_r]

    sos_u = [zero_r for _ in 1:11]
    for a in 1:6
        for b in 1:6
            qab = Q0_Q[a][b]
            if qab != 0
                p = poly_mul_Q(T_pow_Q[a], T_pow_Q[b])
                for k in 1:length(p)
                    sos_u[k] += qab * p[k]
                end
            end
        end
    end
    for a in 1:5
        for b in 1:5
            qab = Q1_Q[a][b]
            if qab != 0
                p = poly_mul_Q(poly_mul_Q(T_pow_Q[a], T_pow_Q[b]), lin_u_Q)
                for k in 1:length(p)
                    sos_u[k] += qab * p[k]
                end
            end
        end
    end

    for k in 0:10
        p_delta_k = get(folded_delta, ("RAD", k), zero_r)
        req(p_delta_k + sos_u[k + 1] == 0, "Exact SOS polynomial identity failed at u^" * string(k))
    end
    for (k, _) in folded_delta
        req(0 <= k[2] <= 10, "Unexpected radial degree")
    end

    f0_num_Q = zero_r
    for i in 1:9
        for j in 1:9
            f0_num_Q += W0_new_Q[i][j] * G0_Q[i][j]
        end
    end
    for i in 1:13
        for j in 1:13
            f0_num_Q += W1_Q[i][j] * G1_Q[i][j]
        end
    end
    for i in 1:6
        for j in 1:6
            f0_num_Q += W5_Q[i][j] * G5_Q[i][j]
        end
    end

    lam_den_Q = zero_r
    for i in 1:9
        for j in 1:9
            lam_den_Q += v0_Q[i] * W0_new_Q[i][j] * v0_Q[j]
        end
    end
    req(f0_num_Q > 0 && lam_den_Q > 0, "f0_num and lam_den must be > 0")

    raw_hi_Q = V_hi_Q * (sa_Q^3) * f0_num_Q / (lam_den_Q * pi32_lo_Q)
    eff_hi_Q = raw_hi_Q * ((one_r + eps_Q)^3)

    claimed_ub = parse_exact_rat(get(cert, "claimed_eff_ub", nothing), "claimed_eff_ub")
    req(eff_hi_Q <= claimed_ub, "Overclaimed bound: exact eff_hi_Q > claimed_eff_ub")
    req(claimed_ub < LIVE_SOTA, "claimed_eff_ub does not strictly beat live SOTA [NW2026-102c]")

    return (
        pivots_total = length(D_w0) + length(D_w1) + length(D_w5) + length(D_q0) + length(D_q1),
        raw_hi_Q = raw_hi_Q,
        eff_hi_Q = eff_hi_Q,
        claimed_ub = claimed_ub,
        gain = LIVE_SOTA - claimed_ub,
        precomp = precomp,
    )
end

function run_negative_controls(valid_cert::Dict{String, Any}, precomp)::Int
    passed = 0
    function expect_reject(name::String, fn::Function)
        try
            fn()
        catch e
            if e isa CertRejectError
                passed += 1
                return
            end
            rethrow(e)
        end
        throw(CertRejectError("Negative control " * name * " FAILED (was unexpectedly accepted)"))
    end

    function mut(fn::Function)
        c = deepcopy(valid_cert)
        fn(c)
        verify_cert_dict(c, precomp)
    end

    expect_reject("NC01_dup_key_top", () -> parse_strict_json("{\"a\": 1, \"a\": 2}"))
    expect_reject("NC02_dup_key_nested", () -> parse_strict_json("{\"g\": {\"sa\": \"7/8\", \"sa\": \"7/8\"}}"))
    expect_reject("NC03_json_float", () -> parse_strict_json("{\"x\": 0.974}"))
    expect_reject("NC04_json_sci", () -> parse_strict_json("{\"x\": 1e-7}"))
    expect_reject("NC05_json_nan", () -> parse_strict_json("{\"x\": NaN}"))
    expect_reject("NC06_lone_surrogate", () -> parse_strict_json("{\"s\": \"\\uD800\"}"))
    expect_reject("NC07_unicode_digits", () -> parse_int_str("\u0669\u0667\u0664", "nc07"))
    expect_reject("NC08_raw_int_str", () -> mut(c -> (c["Q0_den"] = BigInt(1000))))
    expect_reject("NC09_bit_cap", () -> parse_int_str(repeat("9", 200), "nc09"))
    expect_reject("NC10_base_pin_tamper", () -> mut(c -> (c["W0_base_int"][1][1] = "1")))
    expect_reject("NC11_non_psd_Q0", () -> mut(c -> (c["Q0_int"][1][1] = "-1")))
    expect_reject("NC12_non_psd_Q1", () -> mut(c -> (c["Q1_int"][1][1] = "-1")))
    expect_reject("NC13_sos_poly_mismatch", () -> mut(function(c)
        v = parse_int_str(c["Q0_int"][1][1], "q00")
        c["Q0_int"][1][1] = string(v + BigInt(1))
    end))
    expect_reject("NC14_non_psd_W0_new", () -> mut(c -> (c["dW_RR_Q"][1][1] = "-100/1")))
    expect_reject("NC15_overclaimed_bound", () -> mut(function(c)
        cl = parse_exact_rat(c["claimed_eff_ub"], "cl")
        c["claimed_eff_ub"] = string(numerator(cl) - BigInt(1)) * "/" * string(denominator(cl))
    end))
    expect_reject("NC16_live_sota_equality", () -> mut(c -> (c["claimed_eff_ub"] = "974381684617/1000000000000")))
    expect_reject("NC17_forged_volume", () -> mut(c -> (c["geometry"]["V_hi_Q"] = "555/100")))

    return passed
end

function main()
    req(sha256_hex_str("abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", "SHA-256 NIST self-test failed")

    default_cert = joinpath(@__DIR__, "c102c_ub_cert.json")
    skip_nc = false
    cert_path = default_cert
    for arg in ARGS
        if arg == "--no-nc"
            skip_nc = true
        else
            cert_path = arg
        end
    end

    try
        req(isfile(cert_path), "Certificate file not found: " * cert_path)
        raw_bytes = read(cert_path)
        sha = sha256_hex_bytes(raw_bytes)
        raw_text = String(copy(raw_bytes))
        req(isvalid(raw_text), "Invalid UTF-8 in certificate")
        cert = parse_strict_json(raw_text)
        res = verify_cert_dict(cert)
        nc_count = skip_nc ? 0 : run_negative_controls(cert, res.precomp)
        println("CERT_SHA256=", sha)
        println("BASE_PIN_SHA256=", PIN_XIA2026B_BASE_SHA256)
        println("LDLT_STRICT_PD_PIVOTS=", res.pivots_total, "/39")
        println("U_MIN_EXACT=", fmt_rat(EXPECTED_U_MIN))
        println("SOS_IDENTITY_DEGREE=10")
        println("ANGULAR_LEAK_TERMS=0")
        println("RAW_UB_CEIL12=", frac_to_dec_ceil(res.raw_hi_Q, 12))
        println("EFF_UB_CEIL12=", frac_to_dec_ceil(res.eff_hi_Q, 12))
        println("CLAIMED_EFF_UB=", fmt_rat(res.claimed_ub))
        println("LIVE_SOTA_BEATEN=", fmt_rat(LIVE_SOTA))
        println("IMPROVEMENT_DEC12=", frac_to_dec_floor(res.gain, 12))
        println("BUILTIN_NCS_REJECTED=", nc_count, "/17")
        println("VERIFIED: C_102c_UB PASS")
        return 0
    catch e
        if e isa CertRejectError
            println("REJECTED: ", e.msg)
            return 1
        end
        println("REJECTED: unexpected error: ", typeof(e), ": ", e)
        return 1
    end
end

exit(main())
