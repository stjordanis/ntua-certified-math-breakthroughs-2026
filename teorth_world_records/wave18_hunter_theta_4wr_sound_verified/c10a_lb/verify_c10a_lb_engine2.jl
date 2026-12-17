#!/usr/bin/env julia
#=
Engine 2 Independent Zero-Float Pure-Stdlib Verifier for C_10a Lower Bound
(Real Grothendieck Constant K_G^R).

Zero external packages, zero using/import, zero Float16/Float32/Float64,
zero BigFloat/setrounding, zero @assert, zero hardcoded OS paths.
Uses ONLY Julia Core/Base BigInt, Rational{BigInt}, and exact isqrt(BigInt).

Verifies K_G^R > 10000000000/5639315367 = 1.773264899941... strictly beating
live teorth/optimizationproblems SOTA [Kaw2026-10a] 250000000000/140983471389
= 1.77325751406846... by > +7.385e-6.
=#

const PREC = 224
const UNIT = BigInt(1) << PREC
const LIVE_SOTA_NUM = BigInt(250000000000)
const LIVE_SOTA_DEN = BigInt(140983471389)
const LIVE_SOTA = LIVE_SOTA_NUM // LIVE_SOTA_DEN
const MAX_INT_BITS = 512
# Hardcoded canonical SHA-256 pin for all 16 [HJM2026]/[Uyar2026] row payloads + fibre_receipt (DEF-THETA-C10A-01)
const PIN_HJM_UYAR_16ROWS_SHA256 = "2343481817b8ca87e8011233cedd7b50b38b8642d2bb44b37855878453e5817c"

# Pure-Base FIPS 180-4 streaming SHA-256 (zero using/import, zero floats)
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

fmt_canon_rat(r::Rational{BigInt})::String = string(numerator(r)) * "/" * string(denominator(r))

function exact_angular_cap_cost(N_ang::Int, w_list::Vector{Rational{BigInt}})::Rational{BigInt}
    has_best = false
    best = BigInt(0) // BigInt(1)
    word = Vector{Int}(undef, N_ang)
    ext = Vector{Int}(undef, 2 * N_ang)
    word[1] = 1
    for mask in 0:((1 << (N_ang - 1)) - 1)
        for b in 0:(N_ang - 2)
            word[b + 2] = ((mask >> b) & 1) == 1 ? 1 : -1
        end
        for u in 1:N_ang
            ext[u] = word[u]
            ext[u + N_ang] = -word[u]
        end
        acc = BigInt(0) // BigInt(1)
        for j in 1:length(w_list)
            c_j = 0
            for u in 1:N_ang
                c_j += word[u] * ext[u + j]
            end
            acc += w_list[j] * BigInt(c_j)
        end
        val = acc // BigInt(N_ang)
        if !has_best || val > best
            best = val
            has_best = true
        end
    end
    return best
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
                    req(isascii(h), "non-ASCII char in \\u escape")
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
            req(UInt32(c) >= UInt32(0x20), "unescaped control character in JSON string")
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
    elseif match_literal!(sc, "true")
        return true
    elseif match_literal!(sc, "false")
        return false
    elseif match_literal!(sc, "null")
        return nothing
    else
        throw(CertRejectError("invalid JSON token (possibly NaN/Infinity)"))
    end
end

function parse_strict_json(raw::String)::Dict{String, Any}
    sc = JsonScanner(raw, firstindex(raw), lastindex(raw))
    val = parse_json_value!(sc)
    skip_ws!(sc)
    req(sc.pos > sc.len, "trailing content after JSON document")
    req(val isa Dict{String, Any}, "top-level JSON must be an object")
    return val::Dict{String, Any}
end

# ---------------------------------------------------------------------------
# Strict Exact Rational & Integer Parsers (BigInt only, bit-capped)
# ---------------------------------------------------------------------------
function bitlen(n::BigInt)::Int
    n == 0 && return 0
    return ndigits(abs(n); base=2)
end

function is_digits_only(s::AbstractString)::Bool
    isempty(s) && return false
    for ch in s
        if !('0' <= ch <= '9')
            return false
        end
    end
    return true
end

function parse_signed_bigint(s::AbstractString, label::String)::BigInt
    isempty(s) && throw(CertRejectError(label * ": empty integer"))
    if first(s) == '-'
        rest = SubString(s, nextind(s, firstindex(s)))
        req(is_digits_only(rest), label * ": invalid signed integer")
    else
        req(is_digits_only(s), label * ": invalid unsigned integer")
    end
    v = tryparse(BigInt, s)
    req(v !== nothing, label * ": BigInt parse failed")
    bv = v::BigInt
    req(bitlen(bv) <= MAX_INT_BITS, label * ": bit length exceeded")
    return bv
end

function parse_exact_rat(val::Any, label::String)::Rational{BigInt}
    req(val isa String, label * ": must be exact rational string")
    s = strip(val::String)
    req(!isempty(s), label * ": empty string")
    for ch in s
        if ch == '.' || ch == 'e' || ch == 'E' || ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == '+'
            throw(CertRejectError(label * ": forbidden char in rational string"))
        end
    end
    parts = split(s, '/')
    if length(parts) == 2
        num = parse_signed_bigint(parts[1], label * ".num")
        req(is_digits_only(parts[2]), label * ": invalid denominator")
        den = parse_signed_bigint(parts[2], label * ".den")
        req(den > 0, label * ": denominator must be > 0")
        return num // den
    elseif length(parts) == 1
        num = parse_signed_bigint(parts[1], label)
        return num // BigInt(1)
    else
        throw(CertRejectError(label * ": malformed fraction"))
    end
end

function parse_exact_int(val::Any, label::String)::BigInt
    req(val isa BigInt, label * ": must be JSON integer")
    bv = val::BigInt
    req(bitlen(bv) <= MAX_INT_BITS, label * ": bit length exceeded")
    return bv
end

# ---------------------------------------------------------------------------
# 224-Bit Outward-Rounded Fixed-Scale BigInt Interval Arithmetic (Ival)
# ---------------------------------------------------------------------------
struct Ival
    lo::BigInt
    hi::BigInt
end

@inline iv_zero() = Ival(BigInt(0), BigInt(0))
@inline iv_from_int(n::Integer) = (v = BigInt(n) << PREC; Ival(v, v))
@inline function iv_from_rat(r::Rational{BigInt})::Ival
    num = numerator(r) << PREC
    den = denominator(r)
    return Ival(fld(num, den), cld(num, den))
end

@inline iv_add(a::Ival, b::Ival) = Ival(a.lo + b.lo, a.hi + b.hi)
@inline iv_sub(a::Ival, b::Ival) = Ival(a.lo - b.hi, a.hi - b.lo)
@inline iv_neg(a::Ival) = Ival(-a.hi, -a.lo)

@inline function iv_mul(a::Ival, b::Ival)::Ival
    p1 = a.lo * b.lo
    p2 = a.lo * b.hi
    p3 = a.hi * b.lo
    p4 = a.hi * b.hi
    mn = min(min(p1, p2), min(p3, p4))
    mx = max(max(p1, p2), max(p3, p4))
    return Ival(mn >> PREC, -((-mx) >> PREC))
end

@inline function iv_sqr(a::Ival)::Ival
    if a.lo >= 0
        return Ival((a.lo * a.lo) >> PREC, -((-(a.hi * a.hi)) >> PREC))
    elseif a.hi <= 0
        return Ival((a.hi * a.hi) >> PREC, -((-(a.lo * a.lo)) >> PREC))
    else
        m = max(-a.lo, a.hi)
        return Ival(BigInt(0), -((-(m * m)) >> PREC))
    end
end

@inline function iv_div(a::Ival, b::Ival)::Ival
    req(b.lo > 0 || b.hi < 0, "iv_div: divisor contains zero")
    if b.hi < 0
        a = Ival(-a.hi, -a.lo)
        b = Ival(-b.hi, -b.lo)
    end
    lo_num = a.lo << PREC
    hi_num = a.hi << PREC
    lo = a.lo >= 0 ? fld(lo_num, b.hi) : fld(lo_num, b.lo)
    hi = a.hi >= 0 ? cld(hi_num, b.lo) : cld(hi_num, b.hi)
    return Ival(lo, hi)
end

@inline function iv_scale_int(a::Ival, n::Integer)::Ival
    bn = BigInt(n)
    return bn >= 0 ? Ival(a.lo * bn, a.hi * bn) : Ival(a.hi * bn, a.lo * bn)
end

@inline function iv_div_int(a::Ival, n::Integer)::Ival
    bn = BigInt(n)
    req(bn > 0, "iv_div_int: nonpositive divisor")
    return Ival(fld(a.lo, bn), cld(a.hi, bn))
end

function iv_sqrt(a::Ival)::Ival
    req(a.lo >= 0, "iv_sqrt: negative argument")
    lo = isqrt(a.lo << PREC)
    hi_arg = a.hi << PREC
    hi = isqrt(hi_arg)
    if hi * hi < hi_arg
        hi += 1
    end
    return Ival(lo, hi)
end

function iv_atan_inv_int(m::Int)::Ival
    req(m >= 2, "iv_atan_inv_int: m < 2")
    bm = BigInt(m)
    m2 = bm * bm
    pow_m = bm
    lo = BigInt(0)
    hi = BigInt(0)
    k = 0
    gshift = PREC + 24
    gunit = BigInt(1) << gshift
    while true
        denom = BigInt(2 * k + 1) * pow_m
        t_lo = fld(gunit, denom)
        t_hi = cld(gunit, denom)
        if iseven(k)
            lo += t_lo
            hi += t_hi
        else
            lo -= t_hi
            hi -= t_lo
        end
        if t_hi == 0 || (t_hi <= 1 && isodd(k))
            if isodd(k)
                nxt_den = BigInt(2 * k + 3) * pow_m * m2
                hi += cld(gunit, nxt_den)
                break
            end
        end
        pow_m *= m2
        k += 1
    end
    return Ival(lo >> 24, -((-hi) >> 24))
end

function compute_pi_iv()::Ival
    a5 = iv_atan_inv_int(5)
    a239 = iv_atan_inv_int(239)
    return iv_sub(iv_scale_int(a5, 16), iv_scale_int(a239, 4))
end

function iv_cos(x::Ival)::Ival
    req(x.lo >= 0, "iv_cos: negative arg")
    x2 = iv_sqr(x)
    acc = iv_from_int(1)
    term = iv_from_int(1)
    for k in 1:49
        term = iv_div_int(iv_mul(term, x2), (2 * k - 1) * (2 * k))
        acc = isodd(k) ? iv_sub(acc, term) : iv_add(acc, term)
    end
    nxt = iv_div_int(iv_mul(term, x2), 99 * 100)
    rem = nxt.hi
    return Ival(acc.lo - rem, acc.hi + rem)
end

function iv_log_unit(a::BigInt, b::BigInt)::Ival
    req(b > 0 && b <= a <= 2 * b, "iv_log_unit: out of [1,2]")
    a == b && return iv_zero()
    z = iv_div(iv_from_int(a - b), iv_from_int(a + b))
    z2 = iv_sqr(z)
    acc = iv_zero()
    zp = z
    n_terms = 85
    for k in 0:(n_terms - 1)
        acc = iv_add(acc, iv_div_int(zp, 2 * k + 1))
        zp = iv_mul(zp, z2)
    end
    one_m_z2 = iv_sub(iv_from_int(1), z2)
    tail = iv_div(iv_div_int(zp, 2 * n_terms + 1), one_m_z2)
    return iv_scale_int(Ival(acc.lo, acc.hi + tail.hi), 2)
end

const LOG2_IV = iv_log_unit(BigInt(2), BigInt(1))

function iv_log_rat(r::Rational{BigInt})::Ival
    req(r > 0, "iv_log_rat: nonpositive")
    a = numerator(r)
    b = denominator(r)
    k = bitlen(a) - bitlen(b)
    if k < 0
        a <<= -k
    else
        b <<= k
    end
    if a < b
        a <<= 1
        k -= 1
    end
    u = iv_log_unit(a, b)
    return iv_add(u, iv_scale_int(LOG2_IV, k))
end

function iv_erf_pos(z::Ival, two_over_sqrt_pi::Ival)::Ival
    req(z.lo > 0 && z.hi <= (BigInt(3) << PREC), "iv_erf_pos: z out of (0,3]")
    z2 = iv_sqr(z)
    zp = z
    acc = z
    n_terms = 120
    for k in 1:(n_terms - 1)
        zp = iv_div_int(iv_mul(zp, z2), k)
        term = iv_div_int(zp, 2 * k + 1)
        acc = isodd(k) ? iv_sub(acc, term) : iv_add(acc, term)
    end
    nxt = iv_div_int(iv_div_int(iv_mul(zp, z2), n_terms), 2 * n_terms + 1)
    rem = nxt.hi
    return iv_mul(two_over_sqrt_pi, Ival(acc.lo - rem, acc.hi + rem))
end

# ---------------------------------------------------------------------------
# Certified Interval Linear Algebra
# ---------------------------------------------------------------------------
function check_ldlt_pd(M::Matrix{Ival}, label::String)::BigInt
    n = size(M, 1)
    A = copy(M)
    min_piv = BigInt(-1)
    for j in 1:n
        piv = A[j, j]
        req(piv.lo > 0, "LDL^T non-positive pivot at " * label)
        if min_piv < 0 || piv.lo < min_piv
            min_piv = piv.lo
        end
        for i in (j + 1):n
            z = iv_div(A[i, j], piv)
            for k in (j + 1):i
                A[i, k] = iv_sub(A[i, k], iv_mul(z, A[k, j]))
            end
        end
    end
    return min_piv
end

function invert_iv_matrix(M::Matrix{Ival}, label::String)::Matrix{Ival}
    n = size(M, 1)
    aug = Matrix{Ival}(undef, n, 2 * n)
    z0 = iv_zero()
    o1 = iv_from_int(1)
    for i in 1:n
        for j in 1:n
            aug[i, j] = M[i, j]
            aug[i, n + j] = (i == j) ? o1 : z0
        end
    end
    for col in 1:n
        best_r = 0
        best_mag = BigInt(-1)
        for r in col:n
            v = aug[r, col]
            mag = v.lo > 0 ? v.lo : (v.hi < 0 ? -v.hi : BigInt(-1))
            if mag > best_mag
                best_mag = mag
                best_r = r
            end
        end
        req(best_r > 0 && best_mag > 0, "Matrix inversion singular pivot at " * label)
        if best_r != col
            for j in col:(2 * n)
                tmp = aug[col, j]
                aug[col, j] = aug[best_r, j]
                aug[best_r, j] = tmp
            end
        end
        piv = aug[col, col]
        for j in col:(2 * n)
            aug[col, j] = iv_div(aug[col, j], piv)
        end
        for r in 1:n
            r == col && continue
            fac = aug[r, col]
            (fac.lo == 0 && fac.hi == 0) && continue
            for j in col:(2 * n)
                aug[r, j] = iv_sub(aug[r, j], iv_mul(fac, aug[col, j]))
            end
        end
    end
    return aug[:, (n + 1):(2 * n)]
end

function mat_vec(M::Matrix{Ival}, v::Vector{Ival})::Vector{Ival}
    n = size(M, 1)
    m = length(v)
    out = Vector{Ival}(undef, n)
    for i in 1:n
        acc = iv_zero()
        for j in 1:m
            acc = iv_add(acc, iv_mul(M[i, j], v[j]))
        end
        out[i] = acc
    end
    return out
end

function dot_iv(u::Vector{Ival}, v::Vector{Ival})::Ival
    acc = iv_zero()
    for i in 1:length(u)
        acc = iv_add(acc, iv_mul(u[i], v[i]))
    end
    return acc
end

function quad_iv(v::Vector{Ival}, M::Matrix{Ival})::Ival
    return dot_iv(v, mat_vec(M, v))
end

# ---------------------------------------------------------------------------
# Row Struct & Main Certificate Verification
# ---------------------------------------------------------------------------
struct RowData
    index::BigInt
    centre::Rational{BigInt}
    a0::Ival
    b0::Ival
    c0::Ival
    D::Ival
    gamma::Ival
    R_h::Matrix{Ival}
    q0::Vector{Ival}
    q1::Vector{Ival}
    R_k::Matrix{Ival}
    z_k::Vector{Ival}
end

struct PrecompConst
    pi_iv::Ival
    sigma_iv::Ival
    sigma2_iv::Ival
    two_over_sqrt_pi::Ival
    sqrt_13_35::Ival
    cos_tbl::Dict{Tuple{Int, Int}, Ival}
end

function build_precomp()::PrecompConst
    pi_iv = compute_pi_iv()
    sigma2_iv = iv_div(iv_from_int(2), pi_iv)
    sigma_iv = iv_sqrt(sigma2_iv)
    two_over_sqrt_pi = iv_div(iv_from_int(2), iv_sqrt(pi_iv))
    sqrt_13_35 = iv_sqrt(iv_from_rat(BigInt(13) // BigInt(35)))
    cos_tbl = Dict{Tuple{Int, Int}, Ival}()
    for N in (7, 9)
        for j in 1:div(N - 1, 2)
            ang = iv_div_int(iv_scale_int(pi_iv, j), N)
            cos_tbl[(N, j)] = iv_cos(ang)
        end
    end
    return PrecompConst(pi_iv, sigma_iv, sigma2_iv, two_over_sqrt_pi, sqrt_13_35, cos_tbl)
end

function verify_cert_dict(cert::Dict{String, Any}, pc::Union{PrecompConst, Nothing}=nothing)
    for k in ("schema", "claimed_b_upper", "claimed_bound_exact", "q_odd_hermite", "rows", "panels")
        req(haskey(cert, k), "Missing required top-level key: " * k)
    end
    req(cert["schema"] == "teorth_c10a_lb_fullspectrum_heat_v1", "Unexpected schema")

    b_claim = parse_exact_rat(cert["claimed_b_upper"], "claimed_b_upper")
    kg_claim = parse_exact_rat(cert["claimed_bound_exact"], "claimed_bound_exact")
    req(b_claim > 0 && b_claim < 1, "claimed_b_upper must lie in (0, 1)")
    req(kg_claim == (BigInt(1) // BigInt(1)) / b_claim, "claimed_bound_exact != 1 / claimed_b_upper")
    req(kg_claim > LIVE_SOTA, "Live SOTA gate failed: claimed <= Kaw2026-10a")

    raw_q = cert["q_odd_hermite"]
    req(raw_q isa Vector && length(raw_q) == 11, "q_odd_hermite must have 11 entries")
    q_rat = [parse_exact_rat(raw_q[j], "q_odd_hermite") for j in 1:11]
    q1 = q_rat[1]
    req(q1 > 0, "q_1 must be > 0")
    for j in 2:11
        req(-q1 <= q_rat[j] <= q1, "Operator norm violation: |q_m| > q_1")
    end
    q_iv = [iv_from_rat(v) for v in q_rat]
    ceiling_iv = iv_from_rat(b_claim * q1)

    pconst = (pc === nothing) ? build_precomp() : pc::PrecompConst

    raw_rows = cert["rows"]
    req(raw_rows isa Vector && length(raw_rows) >= 2, "rows must be list of >= 2 rows")
    R_cnt = length(raw_rows)
    row_by_pos = Vector{RowData}(undef, R_cnt)
    centres = Vector{Rational{BigInt}}(undef, R_cnt)
    seen_indices = Set{BigInt}()
    has_min_piv = false
    min_piv_global = BigInt(0)
    h_rows = Sha256Ctx()
    sha256_update_str!(h_rows, "C10A_HJM_UYAR_16ROWS_V1\n")

    for pos in 1:R_cnt
        r = raw_rows[pos]
        req(r isa Dict{String, Any}, "row must be object")
        for rk in ("index", "centre", "scale", "repair", "gamma", "fibre_receipt", "angular", "H0", "H1", "K0", "K1", "ell_h", "ell_k", "t")
            req(haskey(r, rk), "row missing key: " * rk)
        end
        idx = parse_exact_int(r["index"], "row.index")
        req(idx >= 0 && !(idx in seen_indices), "Invalid or duplicate row index")
        push!(seen_indices, idx)

        cen = parse_exact_rat(r["centre"], "row.centre")
        req(cen > 0 && cen < 1, "row.centre out of (0, 1)")
        if pos > 1
            req(cen > centres[pos - 1], "Row centres not strictly increasing")
        end
        centres[pos] = cen

        sc = parse_exact_rat(r["scale"], "row.scale")
        req(sc > 0, "row.scale must be > 0")
        sc_iv = iv_from_rat(sc)

        rep_raw = r["repair"]
        req(rep_raw isa Vector && length(rep_raw) == 4, "row.repair must have len 4")
        ev = [parse_exact_rat(rep_raw[s], "row.repair") for s in 1:4]
        for s in 1:4
            req(ev[s] >= 0, "row.repair entry < 0")
        end
        ev_iv = [iv_from_rat(v) for v in ev]

        gam = parse_exact_rat(r["gamma"], "row.gamma")
        req(gam >= 0, "row.gamma < 0")
        gam_iv = iv_from_rat(gam)
        gam_third_iv = iv_from_rat(gam / BigInt(3))

        d_rep = max(BigInt(0) // BigInt(1), max(ev[1], ev[2], ev[3], ev[4]) - ev[2],
                    (BigInt(1) // BigInt(2)) * (ev[1] + ev[2] + ev[3] + ev[4]) - BigInt(2) * ev[2])
        req(d_rep >= 0, "D_rep < 0")
        d_rep_iv = iv_from_rat(d_rep)

        fr_obj = r["fibre_receipt"]
        req(fr_obj isa Dict{String, Any}, "fibre_receipt must be object")
        for fk in ("base", "interior", "exterior")
            req(haskey(fr_obj, fk), "fibre_receipt missing " * fk)
        end
        f_base = parse_exact_rat(fr_obj["base"], "fibre.base")
        f_int = parse_exact_rat(fr_obj["interior"], "fibre.interior")
        f_ext = parse_exact_rat(fr_obj["exterior"], "fibre.exterior")
        req(f_int >= f_ext, "fibre_receipt interior < exterior")
        C_unit_iv = iv_add(iv_from_rat(f_base + f_ext), iv_mul(pconst.sqrt_13_35, iv_from_rat(f_int - f_ext)))

        ang_raw = r["angular"]
        req(ang_raw isa Vector && !isempty(ang_raw), "angular must be non-empty list")
        B_unit = BigInt(0) // BigInt(1)
        G_unit_iv = [iv_zero() for _ in 1:11]
        ang_canon_parts = String[]
        for cap in ang_raw
            req(cap isa Dict{String, Any} && haskey(cap, "N") && haskey(cap, "weights"), "angular cap malformed")
            N_big = parse_exact_int(cap["N"], "angular.N")
            req(N_big == 7 || N_big == 9, "Unsupported angular N")
            N_ang = Int(N_big)
            w_raw = cap["weights"]
            req(w_raw isa Vector && length(w_raw) == div(N_ang - 1, 2), "angular.weights bad len")
            w_list = Rational{BigInt}[parse_exact_rat(z, "angular.weight") for z in w_raw]
            neg_sum = BigInt(0) // BigInt(1)
            for k in 2:length(w_list)
                if w_list[k] < 0
                    neg_sum += -w_list[k]
                end
            end
            req(w_list[1] >= neg_sum, "angular tail positivity violated")
            B_unit += exact_angular_cap_cost(N_ang, w_list)
            push!(ang_canon_parts, string(N_ang) * ":" * join([fmt_canon_rat(z) for z in w_list], ","))
            for j_ang in 1:length(w_list)
                w_iv = iv_from_rat(w_list[j_ang])
                c_iv = pconst.cos_tbl[(N_ang, j_ang)]
                c2_iv = iv_sqr(c_iv)
                cp = c_iv
                for k_m in 1:11
                    G_unit_iv[k_m] = iv_add(G_unit_iv[k_m], iv_mul(w_iv, cp))
                    cp = iv_mul(cp, c2_iv)
                end
            end
        end

        G_iv = [iv_mul(sc_iv, gv) for gv in G_unit_iv]
        for k_m in 1:11
            req(G_iv[k_m].lo >= 0, "Gamma_m not nonnegative")
        end

        mats_iv = Vector{Matrix{Ival}}(undef, 4)
        mats_fr = Vector{Matrix{Rational{BigInt}}}(undef, 4)
        for (mi, mname) in enumerate(("H0", "H1", "K0", "K1"))
            raw_m = r[mname]
            req(raw_m isa Vector && length(raw_m) == 11, mname * " must be 11x11")
            mat_r = Matrix{Rational{BigInt}}(undef, 11, 11)
            for ri_m in 1:11
                row_v = raw_m[ri_m]
                req(row_v isa Vector && length(row_v) == 11, mname * " row len != 11")
                for cj_m in 1:11
                    mat_r[ri_m, cj_m] = parse_exact_rat(row_v[cj_m], mname)
                end
            end
            for ri_m in 1:11
                for cj_m in (ri_m + 1):11
                    req(mat_r[ri_m, cj_m] == mat_r[cj_m, ri_m], mname * " not symmetric")
                end
            end
            mats_fr[mi] = mat_r
            M_iv = Matrix{Ival}(undef, 11, 11)
            for ri_m in 1:11, cj_m in 1:11
                M_iv[ri_m, cj_m] = iv_from_rat(sc * mat_r[ri_m, cj_m])
            end
            mats_iv[mi] = M_iv
        end

        # Check r > 21 tail blocks (4 blocks)
        for slot in 1:4
            M_tail = copy(mats_iv[slot])
            for j in 1:11
                M_tail[j, j] = iv_add(M_tail[j, j], ev_iv[slot])
            end
            piv_t = check_ldlt_pd(M_tail, "tail_slot")
            if !has_min_piv || piv_t < min_piv_global
                min_piv_global = piv_t
                has_min_piv = true
            end
        end

        # Check all 44 transverse degree blocks r = 0..21, side = 0, 1
        M0h = Matrix{Ival}(undef, 11, 11)
        M0k = Matrix{Ival}(undef, 11, 11)
        for side in 0:1
            for r_deg in 0:21
                p_par = 1 - (r_deg % 2)
                slot = 2 * side + p_par + 1  # 1-based Julia index into mats_iv / ev_iv
                M = copy(mats_iv[slot])
                for j in 0:10
                    mm = 2 * j + p_par + r_deg
                    M[j + 1, j + 1] = iv_add(M[j + 1, j + 1], ev_iv[slot])
                    if mm > 21 || (side == 0 && mm == 1)
                        continue
                    end
                    k_m = div(mm, 2) + 1
                    if side == 0
                        M[j + 1, j + 1] = iv_add(M[j + 1, j + 1], iv_sub(G_iv[k_m], q_iv[k_m]))
                    else
                        M[j + 1, j + 1] = iv_add(M[j + 1, j + 1], iv_add(G_iv[k_m], q_iv[k_m]))
                    end
                end
                if side == 0 && r_deg >= 2 && iseven(r_deg)
                    M[1, 1] = iv_add(M[1, 1], gam_third_iv)
                end
                if side == 1 && isodd(r_deg)
                    M[1, 1] = iv_add(M[1, 1], gam_iv)
                end

                if side == 0 && r_deg == 0
                    M0h = M
                    M_chk = M[2:11, 2:11]
                elseif side == 0 && r_deg == 1
                    M_chk = M[2:11, 2:11]
                elseif side == 1 && r_deg == 0
                    M0k = M
                    M_chk = M
                else
                    M_chk = M
                end
                piv_b = check_ldlt_pd(M_chk, "block")
                if !has_min_piv || piv_b < min_piv_global
                    min_piv_global = piv_b
                    has_min_piv = true
                end
            end
        end

        req(r["ell_h"] isa Vector && length(r["ell_h"]) == 11, "ell_h len != 11")
        req(r["ell_k"] isa Vector && length(r["ell_k"]) == 11, "ell_k len != 11")
        lh_fr = Rational{BigInt}[parse_exact_rat(v, "ell_h") for v in r["ell_h"]]
        lk_fr = Rational{BigInt}[parse_exact_rat(v, "ell_k") for v in r["ell_k"]]
        t_fr = parse_exact_rat(r["t"], "t")
        lh_iv = [iv_from_rat(sc * v) for v in lh_fr]
        lk_iv = [iv_from_rat(sc * v) for v in lk_fr]
        t0_iv = iv_from_rat(sc * t_fr)

        # Stream parsed canonical reduced fractions into HJM/Uyar 16-row SHA-256 pin (DEF-THETA-C10A-01)
        sha256_update_str!(h_rows,
            "row=" * string(idx) * "|c=" * fmt_canon_rat(cen) * "|s=" * fmt_canon_rat(sc) *
            "|rep=" * join([fmt_canon_rat(v) for v in ev], ",") * "|g=" * fmt_canon_rat(gam) *
            "|t=" * fmt_canon_rat(t_fr) * "|lh=" * join([fmt_canon_rat(v) for v in lh_fr], ",") *
            "|lk=" * join([fmt_canon_rat(v) for v in lk_fr], ",") * "\n")
        for (mi, mname) in enumerate(("H0", "H1", "K0", "K1"))
            mat_r = mats_fr[mi]
            row_strs = [join([fmt_canon_rat(mat_r[ri_m, cj_m]) for cj_m in 1:11], ",") for ri_m in 1:11]
            sha256_update_str!(h_rows, mname * "=" * join(row_strs, ";") * "\n")
        end
        sha256_update_str!(h_rows, "ang=" * join(ang_canon_parts, "|") * "\n")
        sha256_update_str!(h_rows, "fib=" * fmt_canon_rat(f_base) * "|" * fmt_canon_rat(f_int) * "|" * fmt_canon_rat(f_ext) * "\n")

        D_h = M0h[2:11, 2:11]
        R_h = invert_iv_matrix(D_h, "Dh")
        R_k = invert_iv_matrix(M0k, "M0k")

        g_vec = [M0h[i, 1] for i in 2:11]
        m_00 = M0h[1, 1]
        lh_sub = lh_iv[2:11]
        q0_h = mat_vec(R_h, lh_sub)
        R_h_g = mat_vec(R_h, g_vec)
        q1_h = [iv_neg(iv_mul(pconst.sigma_iv, v)) for v in R_h_g]
        z_k = mat_vec(R_k, lk_iv)

        C_iv = iv_mul(sc_iv, C_unit_iv)
        B_iv = iv_from_rat(sc * B_unit)
        a0 = iv_add(iv_add(iv_add(C_iv, B_iv), ev_iv[2]), iv_add(dot_iv(lk_iv, z_k), dot_iv(lh_sub, q0_h)))
        b0 = iv_mul(pconst.sigma_iv, iv_sub(iv_sub(iv_scale_int(lh_iv[1], 2), t0_iv), iv_scale_int(dot_iv(lh_sub, R_h_g), 2)))
        c0 = iv_mul(pconst.sigma2_iv, iv_add(iv_sub(iv_sub(q_iv[1], G_iv[1]), m_00), dot_iv(g_vec, R_h_g)))
        req(c0.lo > 0, "row quadratic convexity c0 <= 0")

        row_by_pos[pos] = RowData(idx, cen, a0, b0, c0, d_rep_iv, gam_iv, R_h, q0_h, q1_h, R_k, z_k)
    end

    # Unconditional hardcoded SHA-256 pin for all 16 HJM/Uyar rows + fibre_receipt (DEF-THETA-C10A-01 / P36)
    req(R_cnt == 16, "Expected exactly 16 pinned HJM/Uyar rows")
    got_rows_sha = sha256_hexdigest!(h_rows)
    req(got_rows_sha == PIN_HJM_UYAR_16ROWS_SHA256, "HJM/Uyar 16-row + fibre_receipt SHA-256 pin mismatch: got " * got_rows_sha)

    p_cache = Dict{Rational{BigInt}, Tuple{Ival, Ival}}()
    function p0_dp0(xt::Rational{BigInt})::Tuple{Ival, Ival}
        if !haskey(p_cache, xt)
            ln_inv = iv_neg(iv_log_rat(xt))
            req(ln_inv.lo > 0, "Invalid tangent point")
            z_erf = iv_sqrt(ln_inv)
            p_val = iv_erf_pos(z_erf, pconst.two_over_sqrt_pi)
            l_val = iv_sqrt(iv_scale_int(ln_inv, 2))
            dp_val = iv_neg(iv_div(pconst.sigma_iv, l_val))
            p_cache[xt] = (p_val, dp_val)
        end
        return p_cache[xt]
    end

    function row_quad_at_tang(rs::RowData, xt::Rational{BigInt})::Tuple{Ival, Ival, Ival}
        p_v, dp_v = p0_dp0(xt)
        xt_iv = iv_from_rat(xt)
        p2_v = iv_sqr(p_v)
        two_p_dp = iv_scale_int(iv_mul(p_v, dp_v), 2)
        a_q = iv_add(rs.a0, iv_add(iv_mul(rs.D, iv_sub(p_v, iv_mul(xt_iv, dp_v))),
                                   iv_mul(rs.gamma, iv_sub(p2_v, iv_mul(xt_iv, two_p_dp)))))
        b_q = iv_add(rs.b0, iv_add(iv_mul(rs.D, dp_v), iv_mul(rs.gamma, two_p_dp)))
        return (a_q, b_q, rs.c0)
    end

    eval_quad(qt::Tuple{Ival, Ival, Ival}, x_iv::Ival) = iv_add(qt[1], iv_mul(x_iv, iv_add(qt[2], iv_mul(x_iv, qt[3]))))

    has_max = false
    max_env_hi = BigInt(0)
    function check_upper(val_iv::Ival, lbl::String)
        req(val_iv.hi < ceiling_iv.lo, "Envelope bound exceeded at " * lbl)
        if !has_max || val_iv.hi > max_env_hi
            max_env_hi = val_iv.hi
            has_max = true
        end
    end

    # End segments [0, centres[1]] and [centres[end], 1]
    qa_left = row_quad_at_tang(row_by_pos[1], centres[1])
    check_upper(eval_quad(qa_left, iv_from_int(0)), "left_end_0")
    check_upper(eval_quad(qa_left, iv_from_rat(centres[1])), "left_end_x0")

    qa_right = row_quad_at_tang(row_by_pos[end], centres[end])
    check_upper(eval_quad(qa_right, iv_from_rat(centres[end])), "right_end_xlast")
    check_upper(eval_quad(qa_right, iv_from_int(1)), "right_end_1")

    # Contiguous gap-free cubic Bernstein sub-panels across [centres[1], centres[end]]
    raw_panels = cert["panels"]
    req(raw_panels isa Vector && !isempty(raw_panels), "panels must be non-empty list")
    expected_u = centres[1]
    one_rat = BigInt(1) // BigInt(1)

    for (p_idx, pan) in enumerate(raw_panels)
        req(pan isa Dict{String, Any}, "panel must be object")
        for pk in ("pair_index", "left_row", "right_row", "ua", "ub", "x_tangent", "vh", "vk")
            req(haskey(pan, pk), "panel missing " * pk)
        end
        pi_big = parse_exact_int(pan["pair_index"], "panel.pair_index")
        req(0 <= pi_big < R_cnt - 1, "panel.pair_index out of range")
        pi = Int(pi_big) + 1
        ri = row_by_pos[pi]
        rj = row_by_pos[pi + 1]
        lr = parse_exact_int(pan["left_row"], "panel.left_row")
        rr = parse_exact_int(pan["right_row"], "panel.right_row")
        req(lr == ri.index && rr == rj.index, "panel row index mismatch")

        ua = parse_exact_rat(pan["ua"], "panel.ua")
        ub = parse_exact_rat(pan["ub"], "panel.ub")
        xt = parse_exact_rat(pan["x_tangent"], "panel.x_tangent")
        req(ua == expected_u, "panel coverage gap")
        req(ua < ub, "panel ua >= ub")
        req(ri.centre <= ua && ub <= rj.centre, "panel outside pair [x_i, x_j]")
        req(xt > 0 && xt < 1, "panel x_tangent out of (0,1)")
        expected_u = ub

        vh_raw = pan["vh"]
        vk_raw = pan["vk"]
        req(vh_raw isa Vector && length(vh_raw) == 10, "panel.vh len != 10")
        req(vk_raw isa Vector && length(vk_raw) == 11, "panel.vk len != 11")
        vh = [iv_from_rat(parse_exact_rat(v, "panel.vh")) for v in vh_raw]
        vk = [iv_from_rat(parse_exact_rat(v, "panel.vk")) for v in vk_raw]

        qi = row_quad_at_tang(ri, xt)
        qj = row_quad_at_tang(rj, xt)

        dq0 = [iv_sub(ri.q0[k], rj.q0[k]) for k in 1:10]
        dq1 = [iv_sub(ri.q1[k], rj.q1[k]) for k in 1:10]
        dzk = [iv_sub(ri.z_k[k], rj.z_k[k]) for k in 1:11]
        two_vh_dq0 = iv_scale_int(dot_iv(vh, dq0), 2)
        two_vh_dq1 = iv_scale_int(dot_iv(vh, dq1), 2)
        two_vk_dzk = iv_scale_int(dot_iv(vk, dzk), 2)
        vRi = iv_add(quad_iv(vh, ri.R_h), quad_iv(vk, ri.R_k))
        vRj = iv_add(quad_iv(vh, rj.R_h), quad_iv(vk, rj.R_k))

        w_pair = rj.centre - ri.centre
        dx_sub = ub - ua

        function eval_cubic_u(u_rat::Rational{BigInt})::Ival
            x_f = ua + dx_sub * u_rat
            t_f = (x_f - ri.centre) / w_pair
            x_iv = iv_from_rat(x_f)
            t_iv = iv_from_rat(t_f)
            omt_iv = iv_from_rat(one_rat - t_f)
            t1t_iv = iv_from_rat(t_f * (one_rat - t_f))
            vi = eval_quad(qi, x_iv)
            vj = eval_quad(qj, x_iv)
            base = iv_add(iv_mul(omt_iv, vi), iv_mul(t_iv, vj))
            lin_b = iv_add(iv_add(two_vh_dq0, iv_mul(x_iv, two_vh_dq1)), two_vk_dzk)
            quad_b = iv_add(iv_mul(t_iv, vRi), iv_mul(omt_iv, vRj))
            return iv_sub(base, iv_mul(t1t_iv, iv_sub(lin_b, quad_b)))
        end

        y0 = eval_cubic_u(BigInt(0) // BigInt(1))
        y1 = eval_cubic_u(BigInt(1) // BigInt(3))
        y2 = eval_cubic_u(BigInt(2) // BigInt(3))
        y3 = eval_cubic_u(one_rat)
        R1 = iv_sub(iv_sub(iv_scale_int(y1, 27), iv_scale_int(y0, 8)), y3)
        R2 = iv_sub(iv_sub(iv_scale_int(y2, 27), y0), iv_scale_int(y3, 8))
        B0 = y0
        B1 = iv_div_int(iv_sub(iv_scale_int(R1, 2), R2), 18)
        B2 = iv_div_int(iv_sub(iv_scale_int(R2, 2), R1), 18)
        B3 = y3
        check_upper(B0, "panel_B0")
        check_upper(B1, "panel_B1")
        check_upper(B2, "panel_B2")
        check_upper(B3, "panel_B3")
    end

    req(expected_u == centres[end], "Panels did not reach last centre")
    b_max_rat = (max_env_hi // UNIT) / q1
    req(b_max_rat < b_claim, "Final rational envelope check failed")

    return (rows=R_cnt, panels=length(raw_panels), b_claim=b_claim, kg_claim=kg_claim,
            b_max_hi=b_max_rat, precomp=pconst)
end

function rat_to_dec(r::Rational{BigInt}, digits::Int)::String
    sc = BigInt(10) ^ digits
    v = fld(numerator(r) * sc, denominator(r))
    s = string(v)
    if length(s) <= digits
        s = repeat("0", digits - length(s) + 1) * s
    end
    return s[1:(length(s) - digits)] * "." * s[(length(s) - digits + 1):end]
end

function fmt_rat(r::Rational{BigInt})::String
    return denominator(r) == 1 ? string(numerator(r)) : string(numerator(r)) * "/" * string(denominator(r))
end

# ---------------------------------------------------------------------------
# 14 Built-In Adversarial Negative Controls
# ---------------------------------------------------------------------------
function run_negative_controls(base_cert::Dict{String, Any}, pconst::PrecompConst)::Int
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
        throw(CertRejectError("Negative control unexpectedly PASSED: " * name))
    end

    expect_reject("NC01_float_literal", () -> parse_strict_json("{\"a\": 1.5}"))
    expect_reject("NC02_dup_key", () -> parse_strict_json("{\"a\": {\"x\": 1, \"x\": 2}}"))
    expect_reject("NC03_invalid_unicode", () -> parse_strict_json("{\"a\": \"\\uZZZZ\"}"))

    function mut_run(mutator::Function)
        c = deepcopy(base_cert)
        mutator(c)
        verify_cert_dict(c, pconst)
    end

    expect_reject("NC04_sota_equal", () -> mut_run(c -> begin
        c["claimed_b_upper"] = string(LIVE_SOTA_DEN) * "/" * string(LIVE_SOTA_NUM)
        c["claimed_bound_exact"] = string(LIVE_SOTA_NUM) * "/" * string(LIVE_SOTA_DEN)
    end))
    expect_reject("NC05_bound_mismatch", () -> mut_run(c -> (c["claimed_bound_exact"] = "2/1")))
    expect_reject("NC06_opnorm_violation", () -> mut_run(c -> (c["q_odd_hermite"][2] = "-2/1")))
    expect_reject("NC07_nonpos_scale", () -> mut_run(c -> (c["rows"][1]["scale"] = "0")))
    expect_reject("NC08_neg_repair", () -> mut_run(c -> (c["rows"][1]["repair"][1] = "-1/1000000")))
    expect_reject("NC09_neg_gamma", () -> mut_run(c -> (c["rows"][4]["gamma"] = "-1/1000000")))
    expect_reject("NC10_fibre_monotone_fail", () -> mut_run(c -> begin
        fr = c["rows"][1]["fibre_receipt"]
        tmp = fr["interior"]
        fr["interior"] = fr["exterior"]
        fr["exterior"] = tmp
    end))
    expect_reject("NC11_angular_tail_fail", () -> mut_run(c -> (c["rows"][1]["angular"][1]["weights"][1] = "-1/10")))
    expect_reject("NC12_psd_fail", () -> mut_run(c -> begin
        v = parse_exact_rat(c["rows"][6]["H1"][3][3], "tmp") - (BigInt(1) // BigInt(100))
        c["rows"][6]["H1"][3][3] = fmt_rat(v)
    end))
    expect_reject("NC13_panel_gap", () -> mut_run(c -> begin
        ua = parse_exact_rat(c["panels"][1]["ua"], "ua")
        ub = parse_exact_rat(c["panels"][1]["ub"], "ub")
        mid = (ua + ub) / BigInt(2)
        c["panels"][1]["ub"] = fmt_rat(mid)
    end))
    expect_reject("NC14_bernstein_fail", () -> mut_run(c -> begin
        c["claimed_b_upper"] = "5639315360/10000000000"
        c["claimed_bound_exact"] = "10000000000/5639315360"
    end))
    expect_reject("NC15_forged_fibre_pin", () -> mut_run(c -> begin
        for r in c["rows"]
            r["fibre_receipt"] = Dict{String, Any}("base" => "-10", "interior" => "0", "exterior" => "0")
        end
        c["claimed_b_upper"] = "1/100"
        c["claimed_bound_exact"] = "100/1"
    end))
    expect_reject("NC16_non_ascii_digits", () -> parse_exact_rat("1/1000000000\u00b2", "nc16"))

    return passed
end

function main()
    t0 = time_ns()
    default_cert = joinpath(dirname(abspath(@__FILE__)), "c10a_lb_cert.json")
    skip_nc = false
    cert_path = default_cert
    for a in ARGS
        if a == "--no-nc"
            skip_nc = true
        else
            cert_path = a
        end
    end
    try
        req(isfile(cert_path), "Certificate file not found: " * cert_path)
        raw_bytes = read(cert_path)
        req(isvalid(String, raw_bytes), "Invalid UTF-8 in certificate")
        raw_text = String(raw_bytes)
        cert = parse_strict_json(raw_text)
        res = verify_cert_dict(cert)
        nc_count = skip_nc ? 0 : run_negative_controls(cert, res.precomp)
        dt_ms = div(time_ns() - t0, UInt64(1000000))
        println("ROWS_VERIFIED=", res.rows)
        println("PANELS_VERIFIED=", res.panels)
        println("CLAIMED_B_UPPER=", fmt_rat(res.b_claim))
        println("CLAIMED_KG_LOWER=", fmt_rat(res.kg_claim))
        println("CLAIMED_KG_DECIMAL=", rat_to_dec(res.kg_claim, 14))
        println("CERTIFIED_B_MAX_HI_DECIMAL=", rat_to_dec(res.b_max_hi, 15))
        println("LIVE_SOTA_BEATEN=", fmt_rat(LIVE_SOTA))
        println("BUILTIN_NCS_REJECTED=", nc_count, "/16")
        println("ELAPSED_MS=", dt_ms)
        println("VERIFIED: C_10a_LB PASS")
        return 0
    catch e
        if e isa CertRejectError
            println("REJECTED: ", e.msg)
        else
            println("REJECTED: unexpected error: ", typeof(e), ": ", sprint(showerror, e))
        end
        return 1
    end
end

exit(main())
