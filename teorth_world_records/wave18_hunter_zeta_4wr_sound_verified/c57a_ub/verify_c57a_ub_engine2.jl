#!/usr/bin/env julia
#=
Independent Engine 2 Pure-Stdlib Julia Verifier for C_57a UB (Classical Bloch Constant B).
Certifies:
    log k < -11076 // 10^9   and   B < A_AG * exp(log k) < 471856428 // 10^9
strictly beating live [NW2026-57a] (< 4718564447 // 10^10, log k < -11039 // 10^9)!

Referee #14 Hardening Compliance:
  - 0 @assert, 0 Float64/Float32/Float16, 0 float literals, 0 non-stdlib packages.
  - Built-in strict zero-float recursive-descent JSON parser.
  - 192-bit MPFR strict outward-rounded interval arithmetic with strict opposite-direction
    denominator rounding discipline.
  - Elementary self-contained Gamma(x) via recurrence M=20 + exact Bernoulli numbers + certified
    Stirling-Bernoulli alternating remainder (ZERO SpecialFunctions.jl!).
  - Exact Gu+NW strip effective()/step() derivation verification for all 27 vertices.
  - IVT sign-change certification of all 16 Gauss-Legendre roots & certified weights + Bernstein
    ellipse complex-box error bounds.
  - 8 genuine end-to-end forged negative controls ALL REJECTED!
=#

struct CertRejectError <: Exception
    msg::String
end

function require_cond(cond::Bool, msg::String)
    cond || throw(CertRejectError(msg))
    return nothing
end

# ==================== Strict Zero-Float Pure-Stdlib JSON Parser ====================
mutable struct JsonParser
    s::String
    i::Int
    n::Int
end

function jp_skip_ws(p::JsonParser)
    while p.i <= p.n
        c = p.s[p.i]
        if c == ' ' || c == '\t' || c == '\n' || c == '\r'
            p.i = nextind(p.s, p.i)
        else
            break
        end
    end
end

function jp_parse_string(p::JsonParser)::String
    require_cond(p.i <= p.n && p.s[p.i] == '"', "JSON: expected '\"'")
    p.i = nextind(p.s, p.i)
    buf = IOBuffer()
    while p.i <= p.n
        c = p.s[p.i]
        p.i = nextind(p.s, p.i)
        if c == '"'
            return String(take!(buf))
        elseif c == '\\'
            require_cond(p.i <= p.n, "JSON: truncated escape")
            e = p.s[p.i]
            p.i = nextind(p.s, p.i)
            if e == '"' || e == '\\' || e == '/'
                write(buf, e)
            elseif e == 'n'; write(buf, '\n')
            elseif e == 't'; write(buf, '\t')
            elseif e == 'r'; write(buf, '\r')
            else
                throw(CertRejectError("JSON: unsupported escape"))
            end
        else
            write(buf, c)
        end
    end
    throw(CertRejectError("JSON: unterminated string"))
end

function jp_parse_int(p::JsonParser)::BigInt
    start = p.i
    if p.i <= p.n && p.s[p.i] == '-'
        p.i = nextind(p.s, p.i)
    end
    has_digit = false
    while p.i <= p.n && '0' <= p.s[p.i] <= '9'
        has_digit = true
        p.i = nextind(p.s, p.i)
    end
    require_cond(has_digit, "JSON: malformed integer")
    if p.i <= p.n && (p.s[p.i] == '.' || p.s[p.i] == 'e' || p.s[p.i] == 'E')
        throw(CertRejectError("JSON float literal forbidden"))
    end
    return parse(BigInt, SubString(p.s, start, prevind(p.s, p.i)))
end

function jp_parse_value(p::JsonParser)
    jp_skip_ws(p)
    require_cond(p.i <= p.n, "JSON: unexpected EOF")
    c = p.s[p.i]
    if c == '"'
        return jp_parse_string(p)
    elseif c == '{'
        p.i = nextind(p.s, p.i)
        d = Dict{String,Any}()
        jp_skip_ws(p)
        if p.i <= p.n && p.s[p.i] == '}'
            p.i = nextind(p.s, p.i)
            return d
        end
        while true
            jp_skip_ws(p)
            k = jp_parse_string(p)
            require_cond(!haskey(d, k), "JSON: duplicate object key $k")
            jp_skip_ws(p)
            require_cond(p.i <= p.n && p.s[p.i] == ':', "JSON: expected ':'")
            p.i = nextind(p.s, p.i)
            d[k] = jp_parse_value(p)
            jp_skip_ws(p)
            require_cond(p.i <= p.n, "JSON: unterminated object")
            ch = p.s[p.i]
            p.i = nextind(p.s, p.i)
            if ch == '}'
                return d
            end
            require_cond(ch == ',', "JSON: expected ',' or '}'")
        end
    elseif c == '['
        p.i = nextind(p.s, p.i)
        arr = Any[]
        jp_skip_ws(p)
        if p.i <= p.n && p.s[p.i] == ']'
            p.i = nextind(p.s, p.i)
            return arr
        end
        while true
            push!(arr, jp_parse_value(p))
            jp_skip_ws(p)
            require_cond(p.i <= p.n, "JSON: unterminated array")
            ch = p.s[p.i]
            p.i = nextind(p.s, p.i)
            if ch == ']'
                return arr
            end
            require_cond(ch == ',', "JSON: expected ',' or ']'")
        end
    elseif c == '-' || ('0' <= c <= '9')
        return jp_parse_int(p)
    elseif startswith(SubString(p.s, p.i), "true")
        p.i += 4; return true
    elseif startswith(SubString(p.s, p.i), "false")
        p.i += 5; return false
    elseif startswith(SubString(p.s, p.i), "null")
        p.i += 4; return nothing
    else
        throw(CertRejectError("JSON: unexpected char '$c'"))
    end
end

function parse_json_strict(s::String)
    p = JsonParser(s, firstindex(s), lastindex(s))
    v = jp_parse_value(p)
    jp_skip_ws(p)
    require_cond(p.i > p.n, "JSON: trailing characters")
    return v
end

function check_exact_keys(d, expected::Set{String}, ctx::String)
    require_cond(d isa Dict{String,Any}, "$ctx: expected JSON object")
    got = Set{String}(keys(d))
    require_cond(got == expected, "$ctx: key mismatch")
end

function parse_rat(val, ctx::String)::Rational{BigInt}
    require_cond(val isa String && !isempty(val), "$ctx: expected rational string")
    require_cond(!occursin('.', val) && !occursin('e', val) && !occursin('E', val), "$ctx: decimal notation forbidden")
    parts = split(val, '/')
    require_cond(length(parts) == 1 || length(parts) == 2, "$ctx: malformed rational")
    num = tryparse(BigInt, parts[1])
    den = length(parts) == 1 ? BigInt(1) : tryparse(BigInt, parts[2])
    require_cond(num !== nothing && den !== nothing && den > 0, "$ctx: bad rational")
    return num // den
end

function parse_exact_int(val, ctx::String)::Int
    require_cond(val isa BigInt, "$ctx: expected exact integer")
    bx = val::BigInt
    require_cond(BigInt(typemin(Int)) <= bx <= BigInt(typemax(Int)), "$ctx: integer out of Int64 range")
    return Int(bx)
end

# ==================== 192-Bit Strict Outward-Rounded MPFR Interval Arithmetic ====================
setprecision(BigFloat, 192)

struct Iv
    lo::BigFloat
    hi::BigFloat
end

struct CIv
    re::Iv
    im::Iv
end

function bf_dn(x::BigInt)::BigFloat
    return setrounding(BigFloat, RoundDown) do; BigFloat(x) end
end
function bf_up(x::BigInt)::BigFloat
    return setrounding(BigFloat, RoundUp) do; BigFloat(x) end
end
bf_dn(x::Int) = bf_dn(BigInt(x))
bf_up(x::Int) = bf_up(BigInt(x))

iv_int(n::Int) = Iv(bf_dn(n), bf_up(n))
iv_bigint(n::BigInt) = Iv(bf_dn(n), bf_up(n))

function iv_rat(r::Rational{BigInt})::Iv
    num = numerator(r)
    den = denominator(r)
    require_cond(den > 0, "iv_rat: non-positive denominator")
    n_lo = bf_dn(num); n_hi = bf_up(num)
    d_lo = bf_dn(den); d_hi = bf_up(den)
    require_cond(d_lo > 0, "iv_rat: denominator underflow")
    if num >= 0
        lo = setrounding(BigFloat, RoundDown) do; n_lo / d_hi end
        hi = setrounding(BigFloat, RoundUp) do; n_hi / d_lo end
    else
        lo = setrounding(BigFloat, RoundDown) do; n_lo / d_lo end
        hi = setrounding(BigFloat, RoundUp) do; n_hi / d_hi end
    end
    return Iv(lo, hi)
end
iv_nd(n::Int, d::Int) = iv_rat(BigInt(n) // BigInt(d))

function iv_add(a::Iv, b::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do; a.lo + b.lo end
    hi = setrounding(BigFloat, RoundUp) do; a.hi + b.hi end
    return Iv(lo, hi)
end

function iv_sub(a::Iv, b::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do; a.lo - b.hi end
    hi = setrounding(BigFloat, RoundUp) do; a.hi - b.lo end
    return Iv(lo, hi)
end

iv_neg(a::Iv) = Iv(-a.hi, -a.lo)
iv_hull(a::Iv, b::Iv) = Iv(min(a.lo, b.lo), max(a.hi, b.hi))

function iv_abs(a::Iv)::Iv
    a.lo >= 0 && return a
    a.hi <= 0 && return Iv(-a.hi, -a.lo)
    return Iv(BigFloat(0), max(-a.lo, a.hi))
end

function iv_mul(a::Iv, b::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do
        min(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    end
    hi = setrounding(BigFloat, RoundUp) do
        max(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    end
    return Iv(lo, hi)
end

function iv_sq(a::Iv)::Iv
    if a.lo >= 0
        lo = setrounding(BigFloat, RoundDown) do; a.lo * a.lo end
        hi = setrounding(BigFloat, RoundUp) do; a.hi * a.hi end
        return Iv(lo, hi)
    elseif a.hi <= 0
        lo = setrounding(BigFloat, RoundDown) do; a.hi * a.hi end
        hi = setrounding(BigFloat, RoundUp) do; a.lo * a.lo end
        return Iv(lo, hi)
    else
        m = max(-a.lo, a.hi)
        hi = setrounding(BigFloat, RoundUp) do; m * m end
        return Iv(BigFloat(0), hi)
    end
end

function iv_div(a::Iv, b::Iv)::Iv
    require_cond(b.lo > 0 || b.hi < 0, "iv_div: denominator straddles zero")
    if b.hi < 0
        return iv_div(iv_neg(a), iv_neg(b))
    end
    if a.lo >= 0
        lo = setrounding(BigFloat, RoundDown) do; a.lo / b.hi end
        hi = setrounding(BigFloat, RoundUp) do; a.hi / b.lo end
    elseif a.hi <= 0
        lo = setrounding(BigFloat, RoundDown) do; a.lo / b.lo end
        hi = setrounding(BigFloat, RoundUp) do; a.hi / b.hi end
    else
        lo = setrounding(BigFloat, RoundDown) do; a.lo / b.lo end
        hi = setrounding(BigFloat, RoundUp) do; a.hi / b.lo end
    end
    return Iv(lo, hi)
end

iv_mul_int(a::Iv, k::Int) = iv_mul(a, iv_int(k))
iv_div_int(a::Iv, d::Int) = iv_div(a, iv_int(d))

function iv_sqrt(a::Iv)::Iv
    require_cond(a.lo >= 0, "iv_sqrt: negative argument")
    lo = setrounding(BigFloat, RoundDown) do; sqrt(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; sqrt(a.hi) end
    return Iv(lo, hi)
end

function iv_pow_int(a::Iv, n::Int)::Iv
    require_cond(n >= 0, "iv_pow_int: negative exponent")
    res = iv_int(1)
    base = a
    e = n
    while e > 0
        if (e & 1) == 1
            res = iv_mul(res, base)
        end
        e >>= 1
        if e > 0
            base = iv_sq(base)
        end
    end
    return res
end

function iv_exp(a::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do; exp(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; exp(a.hi) end
    return Iv(lo, hi)
end

function iv_log(a::Iv)::Iv
    require_cond(a.lo > 0, "iv_log: non-positive argument")
    lo = setrounding(BigFloat, RoundDown) do; log(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; log(a.hi) end
    return Iv(lo, hi)
end

function iv_pi()::Iv
    lo = setrounding(BigFloat, RoundDown) do; BigFloat(pi) end
    hi = setrounding(BigFloat, RoundUp) do; BigFloat(pi) end
    return Iv(lo, hi)
end

function iv_sin_cos(a::Iv)::Tuple{Iv,Iv}
    # Exact monotone evaluation when a lies inside [-pi/2, pi/2] (zero Lipschitz bloat!);
    # otherwise globally rigorous midpoint + Lipschitz constant 1!
    hp_lo = iv_div_int(iv_pi(), 2).lo
    if a.lo >= -hp_lo && a.hi <= hp_lo
        s_lo = setrounding(BigFloat, RoundDown) do; sin(a.lo) end
        s_hi = setrounding(BigFloat, RoundUp) do; sin(a.hi) end
        if a.lo >= 0
            c_lo = setrounding(BigFloat, RoundDown) do; cos(a.hi) end
            c_hi = setrounding(BigFloat, RoundUp) do; cos(a.lo) end
        elseif a.hi <= 0
            c_lo = setrounding(BigFloat, RoundDown) do; cos(a.lo) end
            c_hi = setrounding(BigFloat, RoundUp) do; cos(a.hi) end
        else
            c1 = setrounding(BigFloat, RoundDown) do; cos(a.lo) end
            c2 = setrounding(BigFloat, RoundDown) do; cos(a.hi) end
            c_lo = min(c1, c2)
            c_hi = BigFloat(1)
        end
        return (Iv(s_lo, s_hi), Iv(c_lo, c_hi))
    end
    mid = setrounding(BigFloat, RoundNearest) do; (a.lo + a.hi) / BigInt(2) end
    rad = setrounding(BigFloat, RoundUp) do; max(a.hi - mid, mid - a.lo) end
    s_lo0 = setrounding(BigFloat, RoundDown) do; sin(mid) end
    s_hi0 = setrounding(BigFloat, RoundUp) do; sin(mid) end
    c_lo0 = setrounding(BigFloat, RoundDown) do; cos(mid) end
    c_hi0 = setrounding(BigFloat, RoundUp) do; cos(mid) end
    s_lo = max(BigFloat(-1), setrounding(BigFloat, RoundDown) do; s_lo0 - rad end)
    s_hi = min(BigFloat(1), setrounding(BigFloat, RoundUp) do; s_hi0 + rad end)
    c_lo = max(BigFloat(-1), setrounding(BigFloat, RoundDown) do; c_lo0 - rad end)
    c_hi = min(BigFloat(1), setrounding(BigFloat, RoundUp) do; c_hi0 + rad end)
    return (Iv(s_lo, s_hi), Iv(c_lo, c_hi))
end

iv_sin(a::Iv) = iv_sin_cos(a)[1]
iv_cos(a::Iv) = iv_sin_cos(a)[2]
iv_tan(a::Iv) = iv_div(iv_sin(a), iv_cos(a))

function iv_sinh(a::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do; sinh(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; sinh(a.hi) end
    return Iv(lo, hi)
end

function iv_cosh(a::Iv)::Iv
    if a.lo >= 0
        lo = setrounding(BigFloat, RoundDown) do; cosh(a.lo) end
        hi = setrounding(BigFloat, RoundUp) do; cosh(a.hi) end
        return Iv(lo, hi)
    elseif a.hi <= 0
        lo = setrounding(BigFloat, RoundDown) do; cosh(a.hi) end
        hi = setrounding(BigFloat, RoundUp) do; cosh(a.lo) end
        return Iv(lo, hi)
    else
        h1 = setrounding(BigFloat, RoundUp) do; cosh(a.lo) end
        h2 = setrounding(BigFloat, RoundUp) do; cosh(a.hi) end
        return Iv(BigFloat(1), max(h1, h2))
    end
end

function iv_tanh(a::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do; tanh(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; tanh(a.hi) end
    return Iv(lo, hi)
end

function iv_asinh(a::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do; asinh(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; asinh(a.hi) end
    return Iv(lo, hi)
end

function iv_acosh(a::Iv)::Iv
    require_cond(a.lo > BigFloat(1), "iv_acosh: argument <= 1")
    lo = setrounding(BigFloat, RoundDown) do; acosh(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; acosh(a.hi) end
    return Iv(lo, hi)
end

function iv_atanh(a::Iv)::Iv
    require_cond(a.lo > BigFloat(-1) && a.hi < BigFloat(1), "iv_atanh: argument outside (-1, 1)")
    lo = setrounding(BigFloat, RoundDown) do; atanh(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; atanh(a.hi) end
    return Iv(lo, hi)
end

function iv_atan(a::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do; atan(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; atan(a.hi) end
    return Iv(lo, hi)
end

function iv_asin(a::Iv)::Iv
    require_cond(a.lo > BigFloat(-1) && a.hi < BigFloat(1), "iv_asin: argument outside (-1, 1)")
    lo = setrounding(BigFloat, RoundDown) do; asin(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; asin(a.hi) end
    return Iv(lo, hi)
end

function iv_acos(a::Iv)::Iv
    require_cond(a.lo > BigFloat(-1) && a.hi < BigFloat(1), "iv_acos: argument outside (-1, 1)")
    lo = setrounding(BigFloat, RoundDown) do; acos(a.hi) end
    hi = setrounding(BigFloat, RoundUp) do; acos(a.lo) end
    return Iv(lo, hi)
end

function iv_gamma_rat(x_fr::Rational{BigInt}, two_pi_iv::Iv)::Iv
    # Elementary certified Gamma(x) via exact recurrence M=20 + exact Bernoulli numbers + Stirling K=12!
    require_cond(x_fr > 0, "iv_gamma_rat: non-positive argument")
    K = 12
    NB = 2 * (K + 1)
    B = Vector{Rational{BigInt}}(undef, NB + 1)
    B[1] = BigInt(1) // BigInt(1)
    for m in 1:NB
        s = BigInt(0) // BigInt(1)
        for j in 0:(m - 1)
            s += (binomial(BigInt(m + 1), BigInt(j)) // BigInt(1)) * B[j + 1]
        end
        B[m + 1] = -s // BigInt(m + 1)
    end
    require_cond(B[3] == BigInt(1) // BigInt(6) && B[5] == BigInt(-1) // BigInt(30) && B[7] == BigInt(1) // BigInt(42),
                 "Bernoulli self-check failed")
    M = 20
    z_fr = x_fr + BigInt(M) // BigInt(1)
    z_iv = iv_rat(z_fr)
    ln_z = iv_log(z_iv)
    half_ln_2pi = iv_div_int(iv_log(two_pi_iv), 2)
    lg = iv_add(iv_sub(iv_mul(iv_sub(z_iv, iv_nd(1, 2)), ln_z), z_iv), half_ln_2pi)

    z_inv = iv_div(iv_int(1), z_iv)
    z_inv2 = iv_sq(z_inv)
    z_pow = z_inv
    for k in 1:K
        coef = iv_rat(B[2 * k + 1] // BigInt(2 * k * (2 * k - 1)))
        lg = iv_add(lg, iv_mul(coef, z_pow))
        z_pow = iv_mul(z_pow, z_inv2)
    end
    om_coef = iv_rat(B[2 * (K + 1) + 1] // BigInt(2 * (K + 1) * (2 * K + 1)))
    om_term = iv_mul(om_coef, z_pow)
    lg = iv_add(lg, iv_hull(iv_int(0), om_term))

    prod_fr = BigInt(1) // BigInt(1)
    for j in 0:(M - 1)
        prod_fr *= (x_fr + BigInt(j) // BigInt(1))
    end
    return iv_div(iv_exp(lg), iv_rat(prod_fr))
end

# ==================== Complex Interval Arithmetic ====================
const ZERO_IV_C = Iv(BigFloat(0), BigFloat(0))
const ONE_IV_C = Iv(BigFloat(1), BigFloat(1))

civ_add(a::CIv, b::CIv) = CIv(iv_add(a.re, b.re), iv_add(a.im, b.im))
civ_sub(a::CIv, b::CIv) = CIv(iv_sub(a.re, b.re), iv_sub(a.im, b.im))
civ_neg(a::CIv) = CIv(iv_neg(a.re), iv_neg(a.im))
civ_conj(a::CIv) = CIv(a.re, iv_neg(a.im))
civ_scale(a::CIv, r::Iv) = CIv(iv_mul(a.re, r), iv_mul(a.im, r))
civ_div_int(a::CIv, d::Int) = CIv(iv_div_int(a.re, d), iv_div_int(a.im, d))
civ_mul(a::CIv, b::CIv) = CIv(
    iv_sub(iv_mul(a.re, b.re), iv_mul(a.im, b.im)),
    iv_add(iv_mul(a.re, b.im), iv_mul(a.im, b.re)),
)
civ_sq(a::CIv) = CIv(iv_sub(iv_sq(a.re), iv_sq(a.im)), iv_mul_int(iv_mul(a.re, a.im), 2))
civ_abs2(a::CIv) = iv_add(iv_sq(a.re), iv_sq(a.im))
civ_abs(a::CIv) = iv_sqrt(civ_abs2(a))

function civ_div(a::CIv, b::CIv)::CIv
    d = civ_abs2(b)
    require_cond(d.lo > 0, "civ_div: division by zero")
    rn = iv_add(iv_mul(a.re, b.re), iv_mul(a.im, b.im))
    in_ = iv_sub(iv_mul(a.im, b.re), iv_mul(a.re, b.im))
    return CIv(iv_div(rn, d), iv_div(in_, d))
end

function civ_pow_int(z::CIv, n::Int)::CIv
    require_cond(n >= 0, "civ_pow_int: negative exponent")
    res = CIv(iv_int(1), iv_int(0))
    base = z
    e = n
    while e > 0
        if (e & 1) == 1
            res = civ_mul(res, base)
        end
        e >>= 1
        if e > 0
            base = civ_sq(base)
        end
    end
    return res
end

function civ_exp(z::CIv)::CIv
    ex = iv_exp(z.re)
    sy, cy = iv_sin_cos(z.im)
    return CIv(iv_mul(ex, cy), iv_mul(ex, sy))
end

function civ_cos(z::CIv)::CIv
    sx, cx = iv_sin_cos(z.re)
    shy = iv_sinh(z.im)
    chy = iv_cosh(z.im)
    return CIv(iv_mul(cx, chy), iv_neg(iv_mul(sx, shy)))
end

function civ_sqrt_principal(z::CIv)::CIv
    r = civ_abs(z)
    if z.re.lo > 0
        u = iv_sqrt(iv_div_int(iv_add(r, z.re), 2))
        v = iv_div(z.im, iv_mul_int(u, 2))
        return CIv(u, v)
    elseif z.im.lo > 0
        v = iv_sqrt(iv_div_int(iv_sub(r, z.re), 2))
        u = iv_div(z.im, iv_mul_int(v, 2))
        return CIv(u, v)
    elseif z.im.hi < 0
        v = iv_neg(iv_sqrt(iv_div_int(iv_sub(r, z.re), 2)))
        u = iv_div(z.im, iv_mul_int(v, 2))
        return CIv(u, v)
    else
        throw(CertRejectError("civ_sqrt_principal: straddles non-positive real axis"))
    end
end

function civ_arg(z::CIv)::Iv
    require_cond(z.re.lo > 0 || z.im.lo > 0 || z.im.hi < 0, "civ_arg: straddles negative real axis")
    corners = ((z.im.lo, z.re.lo), (z.im.lo, z.re.hi), (z.im.hi, z.re.lo), (z.im.hi, z.re.hi))
    lo = setrounding(BigFloat, RoundDown) do; atan(corners[1][1], corners[1][2]) end
    hi = setrounding(BigFloat, RoundUp) do; atan(corners[1][1], corners[1][2]) end
    for k in 2:4
        y, x = corners[k]
        l2 = setrounding(BigFloat, RoundDown) do; atan(y, x) end
        h2 = setrounding(BigFloat, RoundUp) do; atan(y, x) end
        if l2 < lo; lo = l2; end
        if h2 > hi; hi = h2; end
    end
    return Iv(lo, hi)
end

# ==================== Polynomial & Legendre Helpers ====================
function rpoly_mul(a::Vector{Iv}, b::Vector{Iv})::Vector{Iv}
    na = length(a); nb = length(b)
    z0 = iv_int(0)
    out = [z0 for _ in 1:(na + nb - 1)]
    for i in 1:na
        ai = a[i]
        for j in 1:nb
            out[i + j - 1] = iv_add(out[i + j - 1], iv_mul(ai, b[j]))
        end
    end
    return out
end

function cpoly_sq(a::Vector{CIv})::Vector{CIv}
    n = length(a)
    zc = CIv(iv_int(0), iv_int(0))
    out = [zc for _ in 1:(2 * n - 1)]
    for i in 1:n
        ai = a[i]
        out[2 * i - 1] = civ_add(out[2 * i - 1], civ_sq(ai))
        for j in (i + 1):n
            p = civ_mul(ai, a[j])
            out[i + j - 1] = civ_add(out[i + j - 1], CIv(iv_mul_int(p.re, 2), iv_mul_int(p.im, 2)))
        end
    end
    return out
end

function cpoly_moment(poly::Vector{CIv}, u::Int)::CIv
    acc = CIv(iv_int(0), iv_int(0))
    for (idx, v) in enumerate(poly)
        acc = civ_add(acc, civ_div_int(v, u + idx - 1))
    end
    return acc
end

function eval_legendre_p_and_dp(n::Int, x_iv::Iv)::Tuple{Iv,Iv}
    p0 = iv_int(1)
    p1 = x_iv
    for k in 2:n
        pk = iv_div_int(iv_sub(iv_mul_int(iv_mul(x_iv, p1), 2 * k - 1), iv_mul_int(p0, k - 1)), k)
        p0 = p1; p1 = pk
    end
    dp = iv_div(iv_mul_int(iv_sub(p0, iv_mul(x_iv, p1)), n), iv_sub(iv_int(1), iv_sq(x_iv)))
    return (p1, dp)
end

function certify_gauss_legendre(n::Int, nodes_raw, weights_raw)::Vector{Tuple{Iv,Iv}}
    require_cond(8 <= n <= 64, "kite_gl_n out of range")
    require_cond(nodes_raw isa Vector{Any} && length(nodes_raw) == n, "kite_gl_nodes length mismatch")
    require_cond(weights_raw isa Vector{Any} && length(weights_raw) == n, "kite_gl_weights length mismatch")
    nodes_fr = [parse_rat(nodes_raw[k], "kite_gl_nodes[$k]") for k in 1:n]
    weights_fr = [parse_rat(weights_raw[k], "kite_gl_weights[$k]") for k in 1:n]

    delta_fr = BigInt(1) // (BigInt(10) ^ 28)
    tol_w = iv_rat(BigInt(1) // (BigInt(10) ^ 22)).lo
    one_r = BigInt(1) // BigInt(1)
    neg_one_r = BigInt(-1) // BigInt(1)
    prev_lo = one_r
    out = Tuple{Iv,Iv}[]
    for k in 1:n
        xk = nodes_fr[k]; wk = weights_fr[k]
        require_cond(neg_one_r < xk < one_r, "GL node outside (-1, 1)")
        require_cond(wk > 0, "GL weight non-positive")
        lo_fr = xk - delta_fr; hi_fr = xk + delta_fr
        require_cond(hi_fr < prev_lo, "GL nodes not strictly decreasing / disjoint")
        prev_lo = lo_fr
        p_lo, _ = eval_legendre_p_and_dp(n, iv_rat(lo_fr))
        p_hi, _ = eval_legendre_p_and_dp(n, iv_rat(hi_fr))
        sign_change = (p_lo.hi < 0 && p_hi.lo > 0) || (p_lo.lo > 0 && p_hi.hi < 0)
        require_cond(sign_change, "GL node failed IVT Legendre root sign-change check")
        x_iv = Iv(iv_rat(lo_fr).lo, iv_rat(hi_fr).hi)
        _, dp_iv = eval_legendre_p_and_dp(n, x_iv)
        w_iv = iv_div(iv_int(2), iv_mul(iv_sub(iv_int(1), iv_sq(x_iv)), iv_sq(dp_iv)))
        require_cond(iv_abs(iv_sub(iv_rat(wk), w_iv)).hi < tol_w, "GL weight inconsistent with Legendre formula")
        push!(out, (x_iv, w_iv))
    end
    return out
end

# ==================== Gu + NW Strip Vertex Derivation Table ====================
function bilateral(rows::Vector{NTuple{4,Int}})
    out = copy(rows)
    for (lo, hi, k, eps) in rows
        push!(out, (-hi, -lo, -k, -eps))
    end
    return out
end

function strip_effective(strips::Vector{NTuple{4,Int}})
    length(strips) == 1 && return copy(strips)
    require_cond(length(strips) == 2, "strip_effective expects 1 or 2 strips")
    ss = sort(strips)
    (a0, b0, k0, e0) = ss[1]
    (a1, b1, k1, e1) = ss[2]
    require_cond(e0 == e1 && a0 < a1 < b0 < b1 && mod(k0 - k1, 3) != 0, "strip_effective precondition failed")
    k3s = [k for k in 0:5 if !(mod(k, 3) in (mod(k0, 3), mod(k1, 3))) && mod(k, 2) == mod(k0, 2)]
    require_cond(length(k3s) == 1, "strip_effective k3 unique check failed")
    k3 = k3s[1]
    return NTuple{4,Int}[(a0, a1, k0, e0), (a1, b0, k3, -e0), (b0, b1, k1, e1)]
end

function strip_step(sl::Vector{NTuple{4,Int}}, j::Int)
    out = NTuple{4,Int}[]
    for (a, b, k, e) in sl
        if a < j < b
            push!(out, (a - j, b - j, mod(k - j, 6), e))
        elseif j == a
            push!(out, (-6, 0, mod(k - j, 6), e))
        elseif j == b
            push!(out, (0, 6, mod(k - j, 6), e))
        end
    end
    return out
end

function build_expected_vertex_table()
    base = [
        ("P", "sigma", 0, Int[], 3, bilateral([(3,5,3,-1), (5,9,1,1), (9,11,-1,-1)])),
        ("Q", "sin_alpha", 0, Int[], 3, bilateral([(1,7,1,1)])),
        ("E5", "sigma", 5, Int[], 6, NTuple{4,Int}[(-6,-2,-1,-1), (-2,0,1,1), (0,4,3,-1)]),
        ("E7", "sigma", 7, Int[], 6, NTuple{4,Int}[(-4,-2,3,-1), (-2,2,1,1), (2,4,-1,-1)]),
        ("E9", "sigma", 9, Int[], 6, NTuple{4,Int}[(-4,0,-1,-1), (0,2,1,1), (2,6,3,-1)]),
        ("E11", "sigma", 11, Int[], 6, NTuple{4,Int}[(0,6,-1,-1)]),
        ("Q5", "sin_alpha", 5, Int[], 6, NTuple{4,Int}[(-4,2,1,1)]),
        ("Q7", "sin_alpha", 7, Int[], 6, NTuple{4,Int}[(0,6,1,1)]),
    ]
    strip_start = Dict{String,Vector{NTuple{4,Int}}}(
        "E5" => [(-6,0,0,-1), (-2,4,4,-1)],
        "E7" => [(-4,2,2,-1), (-2,4,4,-1)],
        "E9" => [(-4,2,2,-1), (0,6,0,-1)],
        "E11" => [(0,6,0,-1)],
        "Q5" => [(-4,2,2,1)],
        "Q7" => [(0,6,0,1)],
    )
    strip_roots = Dict{String,Tuple{String,Int}}(
        "E5" => ("sigma", 5), "E7" => ("sigma", 7), "E9" => ("sigma", 9),
        "E11" => ("sigma", 11), "Q5" => ("sin_alpha", 5), "Q7" => ("sin_alpha", 7),
    )
    # Self-verify strip_start reproduces Gu base rows
    gu_map = Dict(row[1] => (row[3], row[6]) for row in base[3:end])
    for (nm, sl) in strip_start
        j, rows = gu_map[nm]
        own = sort([(lo, hi, mod(k - j, 6), eps) for (lo, hi, k, eps) in rows])
        eff = sort([(a, b, mod(k, 6), e) for (a, b, k, e) in strip_effective(sl)])
        require_cond(eff == own, "Internal strip_effective mismatch at $nm")
    end
    nw_paths = [
        ("E5", [-4]), ("E7", [-4]), ("E5", [-6]), ("E9", [-4]), ("Q5", [-4]),
        ("E9", [6]), ("E11", [6]), ("E5", [-6, -4]), ("Q7", [6]), ("E7", [-4, -6]),
        ("E9", [-4, -6]), ("E5", [-6, -6]), ("Q5", [-4, -6]), ("E9", [6, 6]), ("E11", [6, 6]),
        ("E5", [-6, -6, -4]), ("Q7", [6, 6]), ("E7", [-4, -6, -6]), ("E9", [-4, -6, -6]),
    ]
    expected = Dict{String,Tuple{String,Int,Vector{Int},Int,Vector{NTuple{4,Int}}}}()
    for (name, parent, j, path, mult, data) in base
        expected[name] = (parent, j, path, mult, data)
    end
    for (nm, path) in nw_paths
        sl = copy(strip_start[nm])
        for jj in path
            sl = strip_step(sl, jj)
        end
        require_cond(length(sl) == 1, "Descendant strip length != 1")
        parent, j0 = strip_roots[nm]
        full_name = nm * join([x >= 0 ? "+$x" : "$x" for x in path])
        expected[full_name] = (parent, j0, path, 6, sl)
    end
    return expected
end

# ==================== Main End-to-End Verification ====================
function verify_cert(cert::Dict{String,Any})
    check_exact_keys(cert, Set([
        "schema", "constant", "direction", "t", "radius",
        "strip_N", "side_terms", "q_modes", "fourier_p0_angle", "fourier_series_order",
        "kite_gl_n", "kite_rho_e", "kite_box_k", "kite_gl_nodes", "kite_gl_weights",
        "vertices", "target_logk", "target_B",
    ]), "root")
    require_cond(cert["schema"] == "c57a_ub_classical_bloch_v1", "root: invalid schema")
    require_cond(cert["constant"] == "C_57a" && cert["direction"] == "UB", "root: constant/direction mismatch")

    t_fr = parse_rat(cert["t"], "t")
    radius_fr = parse_rat(cert["radius"], "radius")
    p0_ang_fr = parse_rat(cert["fourier_p0_angle"], "fourier_p0_angle")
    rho_e_fr = parse_rat(cert["kite_rho_e"], "kite_rho_e")
    target_logk_fr = parse_rat(cert["target_logk"], "target_logk")
    target_B_fr = parse_rat(cert["target_B"], "target_B")

    strip_N = parse_exact_int(cert["strip_N"], "strip_N")
    side_terms = parse_exact_int(cert["side_terms"], "side_terms")
    q_modes = parse_exact_int(cert["q_modes"], "q_modes")
    f_order = parse_exact_int(cert["fourier_series_order"], "fourier_series_order")
    gl_n = parse_exact_int(cert["kite_gl_n"], "kite_gl_n")
    box_k = parse_exact_int(cert["kite_box_k"], "kite_box_k")

    require_cond(t_fr > 0 && t_fr < (BigInt(1) // BigInt(20)), "t out of range")
    require_cond(radius_fr > (BigInt(1) // BigInt(2)), "radius too small")
    require_cond(5 <= strip_N <= 30, "strip_N out of range")
    require_cond(48 <= side_terms <= 128, "side_terms out of range")
    require_cond(q_modes == 2 || q_modes == 4, "q_modes must be 2 or 4")
    require_cond(5 <= f_order <= 15, "fourier_series_order out of range")
    require_cond((BigInt(1) // BigInt(1)) < p0_ang_fr < (BigInt(3) // BigInt(2)), "fourier_p0_angle out of range")
    require_cond((BigInt(1) // BigInt(1)) < rho_e_fr <= (BigInt(4) // BigInt(1)), "kite_rho_e out of (1, 4]")
    require_cond(4 <= box_k <= 16, "kite_box_k out of range")
    require_cond(target_logk_fr < (BigInt(-11039) // (BigInt(10) ^ 9)), "target_logk does not beat [NW2026-57a]")
    require_cond(target_B_fr < (BigInt(4718564447) // (BigInt(10) ^ 10)), "target_B does not beat [NW2026-57a]")

    # 1. Exact vertex table check against Gu + NW strip derivation
    verts_raw = cert["vertices"]
    require_cond(verts_raw isa Vector{Any} && length(verts_raw) == 27, "vertices must have 27 Gu+NW orbits")
    expected_map = build_expected_vertex_table()
    seen = Set{String}()
    parsed_verts = Tuple{String,String,Int,Vector{Int},Int,Int,Int,Vector{NTuple{4,Int}}}[]
    for (idx, v) in enumerate(verts_raw)
        check_exact_keys(v, Set(["name","parent","j","path","mult","m_max","nmax","data"]), "vertices[$idx]")
        name = v["name"]
        require_cond(name isa String && haskey(expected_map, name), "vertices[$idx]: unknown vertex")
        require_cond(!(name in seen), "vertices[$idx]: duplicate vertex $name")
        push!(seen, name)
        exp_parent, exp_j, exp_path, exp_mult, exp_data = expected_map[name]
        require_cond(v["parent"] == exp_parent, "vertices[$idx]: parent mismatch")
        require_cond(parse_exact_int(v["j"], "j") == exp_j, "vertices[$idx]: j mismatch")
        raw_path = v["path"]
        require_cond(raw_path isa Vector{Any}, "vertices[$idx]: path not array")
        got_path = [parse_exact_int(x, "path") for x in raw_path]
        require_cond(got_path == exp_path, "vertices[$idx]: path mismatch")
        require_cond(parse_exact_int(v["mult"], "mult") == exp_mult, "vertices[$idx]: mult mismatch")
        raw_data = v["data"]
        require_cond(raw_data isa Vector{Any} && length(raw_data) == length(exp_data), "vertices[$idx]: data length mismatch")
        got_data = NTuple{4,Int}[]
        for r in raw_data
            require_cond(r isa Vector{Any} && length(r) == 4, "vertices[$idx]: bad data row")
            push!(got_data, (parse_exact_int(r[1],"d"), parse_exact_int(r[2],"d"),
                             parse_exact_int(r[3],"d"), parse_exact_int(r[4],"d")))
        end
        require_cond(got_data == exp_data, "vertices[$idx]: data mismatch vs Gu+NW strip derivation")
        m_max = parse_exact_int(v["m_max"], "m_max")
        nmax = parse_exact_int(v["nmax"], "nmax")
        require_cond(1 <= m_max <= 300 && 20 <= nmax <= 400, "vertices[$idx]: m_max/nmax out of range")
        push!(parsed_verts, (name, exp_parent, exp_j, exp_path, exp_mult, m_max, nmax, exp_data))
    end
    require_cond(length(seen) == 27, "vertices: incomplete coverage")

    # 2. IVT-certified Gauss-Legendre nodes & weights
    gl_pairs = certify_gauss_legendre(gl_n, cert["kite_gl_nodes"], cert["kite_gl_weights"])

    # 3. Fundamental Ahlfors-Grunsky constants (192-bit strict outward MPFR)
    zero_iv = iv_int(0); one_iv = iv_int(1); two_iv = iv_int(2); half_iv = iv_nd(1, 2)
    zero_c = CIv(zero_iv, zero_iv); one_c = CIv(one_iv, zero_iv)
    pi_iv = iv_pi()
    two_pi_iv = iv_mul_int(pi_iv, 2)
    half_pi_iv = iv_div_int(pi_iv, 2)
    s3 = iv_sqrt(iv_int(3))
    sigma = iv_div(one_iv, iv_sqrt(iv_add(one_iv, s3)))
    C_val = iv_add(iv_int(3), iv_mul_int(s3, 2))
    b_val = iv_div_int(iv_add(one_iv, s3), 2)
    ell = iv_mul_int(iv_acosh(b_val), 2)
    kappa = iv_div(two_pi_iv, ell)
    alpha = iv_acos(iv_sqrt(iv_div(iv_add(one_iv, b_val), iv_add(one_iv, C_val))))
    sin_alpha = iv_sin(alpha)
    u12 = iv_div_int(pi_iv, 12)
    de = iv_asinh(iv_mul(iv_div(iv_mul_int(sigma, 2), iv_sub(one_iv, iv_sq(sigma))), iv_sin(u12)))
    gamma = iv_asin(iv_tanh(iv_sub(iv_atanh(sigma), de)))
    rm = iv_tanh(iv_div_int(iv_acosh(C_val), 4))
    mu = iv_div(iv_mul_int(rm, 2), iv_add(one_iv, iv_sq(rm)))

    radius = iv_rat(radius_fr)
    require_cond(radius.hi < rm.lo, "radius >= r_m")

    A_AG = iv_div(
        iv_mul(iv_mul(iv_gamma_rat(BigInt(1) // BigInt(3), two_pi_iv),
                      iv_gamma_rat(BigInt(11) // BigInt(12), two_pi_iv)), sigma),
        iv_gamma_rat(BigInt(1) // BigInt(4), two_pi_iv),
    )

    t_iv = iv_rat(t_fr)
    t2 = iv_sq(t_iv)
    d_iv = iv_div_int(iv_add(one_iv, iv_mul_int(iv_sqrt(iv_sub(one_iv, iv_div_int(iv_mul_int(t2, 9), 4))), 2)), 3)
    dt2 = iv_mul(d_iv, t2)
    aa = iv_div(iv_sub(one_iv, d_iv), dt2)
    bb = iv_div(iv_sub(iv_sub(one_iv, iv_sq(d_iv)), t2), dt2)
    norm_L = iv_add(iv_add(one_iv, iv_div(t_iv, d_iv)), iv_mul(aa, t2))
    require_cond(aa.lo > 0 && bb.lo > half_iv.hi && norm_L.lo > one_iv.hi, "Perturbative parameter sanity failed")

    roots24 = Vector{CIv}(undef, 24)
    for k in 0:23
        sk, ck = iv_sin_cos(iv_mul_int(u12, k))
        roots24[k + 1] = CIv(ck, sk)
    end

    # 4. Poles & Strip area W
    inv_sig = iv_div(one_iv, sigma)
    inv_sig2_m1 = iv_sub(iv_sq(inv_sig), one_iv)
    minus_i_inv_sig = CIv(zero_iv, iv_neg(inv_sig))
    function reflection(w::CIv)::CIv
        denom = civ_sub(civ_conj(w), CIv(zero_iv, inv_sig))
        return civ_add(minus_i_inv_sig, civ_div(CIv(inv_sig2_m1, zero_iv), denom))
    end
    half_ell = iv_div_int(ell, 2)
    exp_half_ell = CIv(iv_exp(half_ell), zero_iv)
    poles = (
        civ_mul(reflection(civ_exp(CIv(half_ell, gamma))), exp_half_ell),
        civ_mul(reflection(civ_exp(CIv(ell, iv_neg(gamma)))), exp_half_ell),
    )
    us = (iv_log(civ_abs(poles[1])), iv_log(civ_abs(poles[2])))
    vs = (iv_neg(civ_arg(poles[1])), iv_neg(civ_arg(poles[2])))
    require_cond(us[1].lo > 0 && us[1].hi < us[2].lo, "Pole u ordering failed")
    require_cond(alpha.hi < vs[1].lo && vs[1].hi < vs[2].lo && vs[2].hi < half_pi_iv.lo, "Pole v ordering failed")

    rm_c = CIv(rm, zero_iv)
    delta_side = iv_div_int(rm, 8)
    delta_c = CIv(delta_side, zero_iv)
    side_tail_rad = iv_rat(BigInt(40) // (BigInt(1) << side_terms)).hi
    side_tail_iv = Iv(-side_tail_rad, side_tail_rad)

    function side(a::CIv, b::CIv, p::CIv)::Iv
        ac = civ_conj(a)
        phi(w) = civ_div(civ_sub(w, a), civ_add(w, ac))
        u = phi(b)
        w = civ_div(civ_mul(phi(p), civ_conj(u)), CIv(civ_abs(u), zero_iv))
        q = civ_div(civ_sub(w, rm_c), civ_sub(one_c, civ_mul(rm_c, w)))
        qc = civ_conj(q)
        val = zero_iv
        for j in 0:7
            x = iv_mul_int(delta_side, 2 * j - 7)
            xc = CIv(x, zero_iv)
            a1_s = civ_div(delta_c, civ_sub(xc, q))
            a2_s = civ_div(civ_neg(civ_mul(delta_c, qc)), civ_sub(one_c, civ_mul(xc, qc)))
            require_cond(civ_abs(a1_s).hi < half_iv.lo && civ_abs(a2_s).hi < half_iv.lo, "side: radius >= 1/2")
            c_val = iv_log(civ_abs(civ_div(civ_sub(xc, q), civ_sub(one_c, civ_mul(xc, qc)))))
            require_cond(iv_abs(c_val).hi < two_iv.lo, "side: |c| >= 2")
            real_s = Iv[c_val]
            deriv_s = Iv[]
            x1 = a1_s; x2 = a2_s
            na1 = civ_neg(a1_s); na2 = civ_neg(a2_s)
            for n in 1:side_terms
                diff = civ_sub(x1, x2)
                push!(real_s, iv_div_int(diff.re, n))
                push!(deriv_s, diff.im)
                x1 = civ_mul(x1, na1)
                x2 = civ_mul(x2, na2)
            end
            poly = rpoly_mul(real_s, deriv_s)
            sub_v = zero_iv
            for i in 1:2:length(poly)
                sub_v = iv_add(sub_v, iv_div_int(iv_mul_int(poly[i], 2), i))
            end
            val = iv_add(val, iv_add(sub_v, side_tail_iv))
        end
        return iv_div(val, two_pi_iv)
    end

    bot(n::Int) = civ_exp(CIv(iv_mul_int(ell, n), iv_neg(alpha)))
    top(n::Int) = civ_exp(CIv(iv_div_int(iv_mul_int(ell, 2 * n + 1), 2), alpha))
    function strip_area(p::CIv)::Iv
        acc = zero_iv
        for n in (-strip_N):strip_N
            acc = iv_add(acc, iv_add(side(bot(n), bot(n + 1), p), side(top(n), top(n - 1), p)))
        end
        return acc
    end

    L0 = iv_sub(iv_div_int(iv_mul_int(ell, 2 * strip_N + 1), 2), us[2])
    require_cond(L0.lo > BigFloat(7), "Strip L0 too small")
    e_mL0 = iv_exp(iv_neg(L0))
    e_m2L0 = iv_sq(e_mL0)
    acosh_C = iv_acosh(C_val)
    c_fac1 = iv_div(iv_mul_int(iv_cos(vs[1]), 2), iv_sub(one_iv, iv_mul_int(e_mL0, 2)))
    c_fac2 = iv_div(iv_div(iv_mul_int(iv_cos(vs[1]), 2), iv_cos(alpha)), iv_sub(one_iv, e_m2L0))
    tail = iv_div(
        iv_mul(iv_div(iv_mul_int(iv_mul(iv_mul(c_fac1, c_fac2), acosh_C), 4), two_pi_iv), e_m2L0),
        iv_sub(one_iv, iv_exp(iv_mul_int(ell, -2))),
    )
    rhombus = (bot(0), bot(1), top(1), top(0))
    WD = zero_iv
    for j in 1:4
        prev_j = j == 1 ? 4 : j - 1
        WD = iv_add(WD, side(rhombus[prev_j], rhombus[j], poles[2]))
    end
    W = iv_mul_int(iv_add(iv_sub(iv_add(strip_area(poles[1]), strip_area(poles[2])), WD), iv_mul_int(tail, 2)), 6)
    require_cond(W.lo > half_iv.hi && W.hi < iv_nd(501, 1000).lo, "W out of sanity range")

    # 5. Developing-map coefficient bounds
    ee = iv_exp(one_iv)
    q_sig = iv_pow_int(sigma, 12)
    om_qs = iv_sub(one_iv, q_sig)
    high = iv_mul(ee, iv_add(iv_div(iv_mul_int(q_sig, 6), iv_sq(om_qs)), iv_div(iv_mul_int(q_sig, 3), iv_mul_int(om_qs, 2))))
    c_dev = iv_div(two_iv, iv_sub(iv_mul_int(s3, 3), iv_mul_int(high, 2)))
    require_cond(c_dev.lo > 0 && c_dev.hi < iv_nd(393, 1000).lo, "c_dev >= 0.393")

    q_rm = iv_pow_int(rm, 12)
    om_qrm = iv_sub(one_iv, q_rm)
    q_rm2 = iv_sq(q_rm)
    T0 = iv_mul(iv_mul(c_dev, iv_mul(ee, q_rm2)),
                iv_add(iv_div(iv_mul_int(iv_sub(two_iv, q_rm), 6), iv_sq(om_qrm)), iv_div(iv_nd(3, 2), om_qrm)))
    T1 = iv_mul(iv_mul(c_dev, iv_mul(ee, q_rm2)),
                iv_add(iv_div(iv_mul_int(iv_add(iv_sub(iv_int(4), iv_mul_int(q_rm, 3)), q_rm2), 6), iv_mul(om_qrm, iv_sq(om_qrm))),
                       iv_div(iv_mul(iv_nd(3, 2), iv_sub(two_iv, q_rm)), iv_sq(om_qrm))))
    rm2 = iv_sq(rm)
    den13 = iv_sub(iv_int(13), iv_mul_int(rm2, 15))
    a1 = iv_neg(iv_div(iv_sub(one_iv, iv_mul_int(rm2, 3)), den13))
    err1 = iv_add(iv_mul(iv_neg(a1), T0), iv_div(iv_mul_int(iv_mul(iv_sub(one_iv, rm2), T1), 12), den13))
    rho_sum = iv_add(iv_add(iv_abs(a1), T0), err1)
    require_cond(rho_sum.hi < iv_nd(1, 100).lo, "rho_sum >= 0.01")
    es = iv_add(iv_mul_int(iv_add(T0, err1), 2), iv_div(iv_mul_int(iv_sq(rho_sum), 2), iv_sub(one_iv, rho_sum)))

    # 6. Certified q_lower via 4-mode (or 2-mode) reciprocal Fourier series
    ang_iv = iv_rat(p0_ang_fr)
    p0_iv = iv_exp(iv_neg(iv_mul(kappa, ang_iv)))
    Cf_iv = iv_div(one_iv, iv_mul(iv_mul_int(iv_tanh(iv_div_int(de, 2)), 2), iv_cos(ang_iv)))
    require_cond(Cf_iv.lo > 0 && Cf_iv.hi < BigFloat(17), "Fourier Cf >= 17")
    m0 = iv_tan(iv_sub(iv_atan(iv_div(sin_alpha, iv_sinh(iv_div_int(ell, 4)))), iv_div_int(pi_iv, 3)))
    a_par = iv_mul(kappa, gamma)
    fc = iv_div(one_iv, iv_mul(iv_mul(s3, A_AG), iv_mul_int(iv_cos(gamma), 2)))
    r0 = iv_mul(p0_iv, iv_exp(a_par))
    rem1_ub = iv_div(iv_mul(Cf_iv, iv_pow_int(p0_iv, 3)), iv_sub(one_iv, p0_iv))
    rem2_ub = iv_div(iv_mul(Cf_iv, iv_pow_int(r0, 3)), iv_sub(one_iv, r0))
    rhs1 = iv_add(iv_neg(iv_div(m0, iv_mul_int(ell, 2))), Iv(-rem1_ub.hi, rem1_ub.hi))
    rhs2 = iv_add(iv_div_int(iv_sub(fc, iv_div(one_iv, ell)), 2), Iv(-rem2_ub.hi, rem2_ub.hi))
    d2 = iv_div(iv_add(rhs2, iv_mul(rhs1, iv_sinh(a_par))), iv_sub(iv_cosh(iv_mul_int(a_par, 2)), iv_mul(m0, iv_sinh(a_par))))
    d1 = iv_add(rhs1, iv_mul(m0, d2))

    Y_poly = Iv[iv_mul(d2, ell), iv_neg(iv_mul(d1, ell)), zero_iv, iv_mul(d1, ell), iv_mul(d2, ell)]
    Ynorm = iv_mul_int(iv_mul(ell, iv_add(iv_abs(d1), iv_abs(d2))), 2)
    Znorm = iv_div(iv_mul_int(iv_mul(iv_mul(Cf_iv, ell), iv_pow_int(p0_iv, 3)), 2), iv_sub(one_iv, p0_iv))
    YZ = iv_add(Ynorm, Znorm)
    require_cond(YZ.hi < iv_nd(1, 10).lo, "Ynorm + Znorm >= 0.1")
    om_YZ = iv_sub(one_iv, YZ)
    om_Y = iv_sub(one_iv, Ynorm)
    errorN = iv_mul(ell, iv_add(iv_div(Znorm, iv_sq(om_YZ)), iv_div(iv_pow_int(Ynorm, f_order + 1), om_Y)))

    neg_Y = [iv_neg(c) for c in Y_poly]
    Y_pows = Vector{Vector{Iv}}()
    push!(Y_pows, Iv[one_iv])
    for _ in 1:f_order
        push!(Y_pows, rpoly_mul(Y_pows[end], neg_Y))
    end

    function fourier_c(n::Int)::Iv
        acc = zero_iv
        for k in 0:f_order
            idx_c = n + 2 * k + 1
            if 1 <= idx_c <= length(Y_pows[k + 1])
                acc = iv_add(acc, Y_pows[k + 1][idx_c])
            end
        end
        acc = iv_mul(ell, acc)
        return iv_add(acc, Iv(-errorN.hi, errorN.hi))
    end

    function kernel(n::Int, v::Iv)::Iv
        x = iv_mul_int(kappa, n)
        tv = iv_tan(v)
        num = iv_add(
            iv_mul(iv_sub(x, tv), iv_exp(iv_neg(iv_mul(x, v)))),
            iv_mul(iv_add(x, tv), iv_exp(iv_neg(iv_mul(x, iv_sub(pi_iv, v))))),
        )
        den = iv_sub(one_iv, iv_exp(iv_neg(iv_mul(two_pi_iv, x))))
        return iv_div(num, den)
    end

    cs = [fourier_c(n) for n in 1:q_modes]
    M_tail = q_modes + 1
    c_tail_ub = if q_modes == 2
        iv_mul(ell, iv_add(Znorm, iv_div(iv_sq(YZ), om_YZ)))
    else
        iv_mul(ell, iv_add(iv_mul(Znorm, iv_add(one_iv, iv_add(iv_mul_int(Ynorm, 2), Znorm))),
                           iv_div(iv_pow_int(YZ, 3), om_YZ)))
    end

    half_s3 = iv_div_int(s3, 2)
    qlow = zero_iv
    for i in 1:2
        u = us[i]; v = vs[i]
        r = iv_exp(iv_neg(iv_mul(kappa, v)))
        require_cond(iv_mul_int(kappa, M_tail).lo > iv_tan(v).hi, "Fourier tail kernel check failed")
        e_mp = iv_exp(iv_neg(iv_mul(iv_mul_int(kappa, M_tail), pi_iv)))
        k_fac = iv_div(iv_mul_int(iv_add(one_iv, e_mp), 2), iv_sub(one_iv, iv_sq(e_mp)))
        tailL = iv_div(
            iv_mul(iv_mul(k_fac, kappa), iv_mul(iv_pow_int(r, M_tail), iv_sub(iv_int(M_tail), iv_mul_int(r, M_tail - 1)))),
            iv_sq(iv_sub(one_iv, r)),
        )
        q_sum = zero_iv
        for n in 1:q_modes
            sgn = (n % 2 == 0) ? one_iv : iv_neg(one_iv)
            fac = iv_sub(sgn, iv_exp(iv_neg(iv_mul(iv_mul_int(kappa, n), pi_iv))))
            term = iv_mul(iv_mul(iv_mul(cs[n], fac), kernel(n, v)), iv_sin(iv_mul(iv_mul_int(kappa, n), u)))
            q_sum = iv_add(q_sum, term)
        end
        qlow = iv_add(qlow, iv_mul(half_s3, iv_sub(q_sum, iv_mul(c_tail_ub, tailL))))
    end
    require_cond(qlow.lo > 0, "qlow <= 0")

    # 7. X0 and E0 across all 27 vertices
    mu_c = CIv(mu, zero_iv)
    function chart_step(p::CIv, j::Int)::CIv
        z = civ_mul(p, roots24[mod(-j, 24) + 1])
        return civ_div(civ_sub(mu_c, z), civ_sub(one_c, civ_mul(mu_c, z)))
    end
    function mean_arc(n::Int, lo::Int, hi::Int)::CIv
        n == 0 && return CIv(iv_nd(hi - lo, 24), zero_iv)
        num = civ_sub(roots24[mod(hi * n, 24) + 1], roots24[mod(lo * n, 24) + 1])
        den = iv_mul_int(two_pi_iv, n)
        return CIv(iv_div(num.im, den), iv_neg(iv_div(num.re, den)))
    end

    function mode_energy(m::Int, plus::Vector{CIv}, minus::Vector{CIv})::Iv
        nlen = length(plus)
        if m == 0
            acc = zero_iv
            for j in 1:nlen
                gj = plus[j].re
                acc = iv_add(acc, iv_div_int(iv_sq(gj), 2 * j))
                for k in (j + 1):nlen
                    acc = iv_add(acc, iv_div_int(iv_mul_int(iv_mul(gj, plus[k].re), 2), j + k))
                end
            end
            return acc
        end
        L = (m <= nlen) ? civ_scale(plus[m], iv_int(2 * m)) : zero_c
        H = Vector{CIv}(undef, nlen)
        for idx in 1:nlen
            n = idx - 1
            if n == m - 1
                H[idx] = zero_c
            else
                sc = iv_nd(n + m + 1, n - m + 1)
                H[idx] = civ_add(civ_scale(plus[idx], sc), civ_conj(minus[idx]))
            end
        end
        i1 = civ_sub(cpoly_moment(H, m + 1), civ_div_int(L, 4 * m * m))
        i2_sq = zero_iv
        for j in 1:nlen
            hjr = H[j].re; hji = H[j].im
            i2_sq = iv_add(i2_sq, iv_div_int(iv_add(iv_sq(hjr), iv_sq(hji)), 2 * j))
            for k in (j + 1):nlen
                dot = iv_add(iv_mul(hjr, H[k].re), iv_mul(hji, H[k].im))
                i2_sq = iv_add(i2_sq, iv_div_int(iv_mul_int(dot, 2), j + k))
            end
        end
        s2 = zero_c
        for idx in 1:nlen
            n = idx - 1
            s2 = civ_add(s2, civ_div_int(H[idx], (n + m + 1) * (n + m + 1)))
        end
        cross = civ_mul(civ_conj(L), s2).re
        i2 = iv_add(iv_sub(i2_sq, iv_mul_int(cross, 2)), iv_div_int(iv_mul_int(civ_abs2(L), 2), 8 * m * m * m))
        return iv_div_int(iv_sub(i2, iv_mul_int(civ_abs2(i1), 2 * m)), 2)
    end

    rad2 = iv_sq(radius)
    rad_over_rm_12 = iv_pow_int(iv_div(radius, rm), 12)
    t_aa_m_bb2 = iv_mul(t_iv, iv_sub(aa, iv_div_int(bb, 2)))
    t_bb_half = iv_div_int(iv_mul(t_iv, bb), 2)
    inv_d = iv_div(one_iv, d_iv)
    eps_g_tol = iv_rat(BigInt(1) // (BigInt(10) ^ 6)).lo

    eps_g_max = zero_iv
    X0_tot = zero_iv
    E0_tot = zero_iv
    ndisk = 0
    v_list = Tuple{String,CIv,Int,Int,Int,Vector{NTuple{4,Int}}}[]

    for (name, parent_nm, j_orig, path, mult, m_max, nmax, data) in parsed_verts
        ndisk += mult
        p_init = (parent_nm == "sigma") ? sigma : sin_alpha
        p = CIv(p_init, zero_iv)
        if j_orig != 0
            p = chart_step(p, j_orig)
        end
        for jj in path
            p = chart_step(p, jj)
        end
        j_eff = isempty(path) ? j_orig : 0
        s_sgn = (j_orig != 0 || !isempty(path)) ? 1 : -1
        e1 = iv_mul(a1, rad_over_rm_12)
        if s_sgn < 0
            e1 = iv_neg(e1)
        end
        ap = civ_abs(p)
        require_cond(ap.lo > radius.hi, "$name: |p| <= radius")
        tail_g = iv_add(
            iv_div(iv_pow_int(iv_div(radius, ap), nmax + 1), iv_sub(ap, radius)),
            iv_div(iv_pow_int(radius, nmax + 1), iv_sub(one_iv, radius)),
        )
        require_cond(tail_g.hi < eps_g_tol, "$name: G truncation tail >= 1e-6")
        if tail_g.hi > eps_g_max.hi
            eps_g_max = tail_g
        end

        p_inv = civ_div(one_c, p)
        pc = civ_conj(p)
        G = Vector{CIv}(undef, nmax + 1)
        p_inv_pow = p_inv; pc_pow = pc; r_pow = one_iv
        for n in 0:nmax
            G[n + 1] = civ_scale(civ_sub(p_inv_pow, pc_pow), r_pow)
            p_inv_pow = civ_mul(p_inv_pow, p_inv)
            pc_pow = civ_mul(pc_pow, pc)
            r_pow = iv_mul(r_pow, radius)
        end

        ccache = Dict{Int,Tuple{CIv,CIv,CIv}}()
        function get_coeffs(n::Int)::Tuple{CIv,CIv,CIv}
            haskey(ccache, n) && return ccache[n]
            ch = zero_c; H_c = zero_c; D_c = zero_c
            for (lo, hi, k, eps) in data
                arc = mean_arc(n, lo, hi)
                h = civ_mul(roots24[mod(4 * (k - j_eff), 24) + 1], arc)
                ch = civ_add(ch, arc)
                H_c = civ_add(H_c, h)
                D_c = eps > 0 ? civ_add(D_c, h) : civ_sub(D_c, h)
            end
            iD_d = CIv(iv_neg(iv_mul(D_c.im, inv_d)), iv_mul(D_c.re, inv_d))
            third = civ_sub(iD_d, civ_scale(H_c, t_bb_half))
            res = (ch, H_c, third)
            ccache[n] = res
            return res
        end

        i0 = zero_iv
        c0_re = get_coeffs(0)[1].re
        for n in 0:nmax
            Gn = G[n + 1]
            i0 = iv_add(i0, iv_div_int(iv_mul(civ_abs2(Gn), c0_re), 2 * n + 2))
            for k in (n + 1):nmax
                prod = civ_mul(civ_mul(Gn, civ_conj(G[k + 1])), get_coeffs(n - k)[1])
                i0 = iv_add(i0, iv_div_int(iv_mul_int(prod.re, 2), n + k + 2))
            end
        end
        g2 = cpoly_sq(G)
        i1 = zero_iv
        for (idx, c) in enumerate(g2)
            n = idx - 1
            t_main = civ_div_int(get_coeffs(n - 2)[2], n + 2)
            t_e1 = civ_div_int(civ_scale(civ_sub(get_coeffs(n - 14)[2], get_coeffs(n + 10)[2]), e1), n + 14)
            i1 = iv_add(i1, civ_mul(c, civ_add(t_main, t_e1)).re)
        end
        X0_v = iv_div_int(iv_mul(rad2, iv_add(i0, i1)), 2)

        Gc = [civ_conj(g) for g in G]
        function polar(m::Int)::Vector{CIv}
            F = [zero_c for _ in 1:(nmax + 13)]
            for n in 0:nmax
                g = G[n + 1]
                u = n - 3 - m
                F[n + 1] = civ_add(
                    F[n + 1],
                    civ_add(
                        civ_mul(g, get_coeffs(u)[3]),
                        civ_scale(civ_mul(Gc[n + 1], get_coeffs(-n - 1 - m)[1]), t_aa_m_bb2),
                    ),
                )
                d_u = civ_sub(get_coeffs(u - 12)[3], get_coeffs(u + 12)[3])
                F[n + 13] = civ_add(F[n + 13], civ_scale(civ_mul(g, d_u), e1))
            end
            return F
        end
        E0_sum = zero_iv
        for m in 0:m_max
            E0_sum = iv_add(E0_sum, mode_energy(m, polar(m), polar(-m)))
        end
        E0_v = iv_mul(rad2, E0_sum)

        X0_tot = iv_add(X0_tot, iv_mul_int(X0_v, mult))
        E0_tot = iv_add(E0_tot, iv_mul_int(E0_v, mult))
        push!(v_list, (name, p, j_eff, s_sgn, mult, data))
    end

    # 8. Rigorous Kite X Quadrature
    x0_k = iv_pow_int(sigma, 12)
    om_x0k = iv_sub(one_iv, x0_k)
    Kt = iv_add(iv_div(iv_nd(27, 2), om_x0k), iv_div(iv_mul_int(x0_k, 6), iv_sq(om_x0k)))
    cA2 = iv_mul(iv_mul(c_dev, ee), Kt)
    sig_over_rm_12 = iv_pow_int(iv_div(sigma, rm), 12)
    dA_max = iv_add(iv_mul(err1, sig_over_rm_12), iv_mul(cA2, iv_sq(x0_k)))
    Bmax = iv_mul(iv_abs(a1), sig_over_rm_12)
    require_cond(iv_add(Bmax, dA_max).hi < iv_nd(5, 100).lo, "Kite Bmax + dA_max >= 0.05")
    den_k = iv_mul(iv_sub(iv_sub(one_iv, Bmax), dA_max), iv_sub(one_iv, Bmax))
    ce1 = iv_div(iv_mul_int(iv_mul(err1, iv_add(one_iv, Bmax)), 2), den_k)
    ce2 = iv_div(iv_mul_int(iv_mul(cA2, iv_add(one_iv, Bmax)), 2), den_k)

    mu2_c = CIv(iv_sq(mu), zero_iv)
    function r_b_civ(phi_c::CIv)::CIv
        cp = civ_cos(phi_c)
        return civ_div(mu_c, civ_add(cp, civ_sqrt_principal(civ_sub(civ_sq(cp), mu2_c))))
    end
    tol_rb = iv_rat(BigInt(1) // (BigInt(10) ^ 25)).lo
    require_cond(iv_abs(iv_sub(r_b_civ(zero_c).re, rm)).hi < tol_rb, "r_b(0) != r_m")
    require_cond(iv_abs(iv_sub(r_b_civ(CIv(u12, zero_iv)).re, sigma)).hi < tol_rb, "r_b(pi/12) != sigma")

    re_iv = iv_rat(rho_e_fr)
    inv_re = iv_div(one_iv, re_iv)
    Ae = iv_div_int(iv_add(re_iv, inv_re), 2)
    Be = iv_div_int(iv_sub(re_iv, inv_re), 2)
    e_boxes = CIv[]
    for i in 0:(box_k - 1)
        xlo = iv_add(iv_neg(Ae), iv_div_int(iv_mul_int(Ae, 2 * i), box_k))
        xhi = iv_add(iv_neg(Ae), iv_div_int(iv_mul_int(Ae, 2 * (i + 1)), box_k))
        xr = Iv(xlo.lo, xhi.hi)
        for j in 0:(box_k - 1)
            ylo = iv_add(iv_neg(Be), iv_div_int(iv_mul_int(Be, 2 * j), box_k))
            yhi = iv_add(iv_neg(Be), iv_div_int(iv_mul_int(Be, 2 * (j + 1)), box_k))
            push!(e_boxes, CIv(xr, Iv(ylo.lo, yhi.hi)))
        end
    end
    # Exact Trefethen (2008) Theorem 4.5 2D Gauss-Legendre error prefactor:
    # (256/15) * rho_e^(-2n) / (1 - rho_e^(-2)) = (256/15) * rho_e^(2 - 2n) / (rho_e^2 - 1)
    gl_err_prefac = iv_div(iv_mul(iv_nd(256, 15), iv_pow_int(inv_re, 2 * gl_n)), iv_sub(one_iv, iv_sq(inv_re)))
    hth = iv_div_int(u12, 2)
    hth_c = CIv(hth, zero_iv)
    rad_c = CIv(radius, zero_iv)
    inv_2pi_c = CIv(iv_div(one_iv, two_pi_iv), zero_iv)
    rm_inv_c = CIv(iv_div(one_iv, rm), zero_iv)
    inv_rm2_c = CIv(iv_div(one_iv, rm2), zero_iv)
    ce1_c = CIv(ce1, zero_iv)
    ce2_c = CIv(ce2, zero_iv)
    im_tol = iv_rat(BigInt(1) // (BigInt(10) ^ 14)).lo

    XK_tot = zero_iv
    for (name, p, j_eff, s_sgn, mult, data) in v_list
        pb = civ_conj(p)
        sa1_c = CIv(s_sgn > 0 ? a1 : iv_neg(a1), zero_iv)
        sub_xk = zero_iv
        for (lo, hi, k, eps) in data
            require_cond(mod(hi - lo, 2) == 0 && mod(lo - (s_sgn == 1 ? 0 : 1), 2) == 0, "$name: kite parity failed")
            H_c = roots24[mod(4 * (k - j_eff), 24) + 1]
            Hb_c = civ_conj(H_c)
            for a_sec in lo:2:(hi - 2)
                for half in 0:1
                    th0 = iv_mul(iv_add(iv_int(a_sec), iv_add(half_iv, iv_int(half))), u12)
                    a_u12 = iv_mul_int(u12, a_sec)
                    ap2_u12 = iv_mul_int(u12, a_sec + 2)

                    function prep_x(zx::CIv)
                        th = civ_add(CIv(th0, zero_iv), civ_mul(hth_c, zx))
                        phi = (half == 0) ? civ_sub(th, CIv(a_u12, zero_iv)) : civ_sub(CIv(ap2_u12, zero_iv), th)
                        rb = r_b_civ(phi)
                        dr = civ_div_int(civ_sub(rb, rad_c), 2)
                        e = civ_exp(CIv(iv_neg(th.im), th.re))
                        eb = civ_exp(CIv(th.im, iv_neg(th.re)))
                        H_eb2 = civ_mul(H_c, civ_sq(eb))
                        Hb_e2 = civ_mul(Hb_c, civ_sq(e))
                        jac_x = civ_mul(civ_mul(hth_c, dr), inv_2pi_c)
                        e_abs_ub = iv_exp(iv_neg(th.im))
                        eb_abs_ub = iv_exp(th.im)
                        return (dr, e, eb, H_eb2, Hb_e2, jac_x, e_abs_ub, eb_abs_ub)
                    end

                    function eval_xy(px, zy::CIv)::CIv
                        dr, e, eb, H_eb2, Hb_e2, jac_x, _, _ = px
                        r = civ_add(rad_c, civ_mul(dr, civ_add(one_c, zy)))
                        xi = civ_mul(r, e); ze = civ_mul(r, eb)
                        G_v = civ_sub(civ_div(one_c, civ_sub(p, xi)), civ_div(pb, civ_sub(one_c, civ_mul(pb, xi))))
                        Gb_v = civ_sub(civ_div(one_c, civ_sub(pb, ze)), civ_div(p, civ_sub(one_c, civ_mul(p, ze))))
                        Bx = civ_mul(sa1_c, civ_pow_int(civ_mul(xi, rm_inv_c), 12))
                        Bz = civ_mul(sa1_c, civ_pow_int(civ_mul(ze, rm_inv_c), 12))
                        r2 = civ_mul(xi, ze)
                        eta = civ_add(civ_mul(ce1_c, civ_pow_int(civ_mul(r2, inv_rm2_c), 6)),
                                      civ_mul(ce2_c, civ_pow_int(r2, 12)))
                        oBx = civ_add(one_c, Bx); oBz = civ_add(one_c, Bz)
                        t1 = civ_mul(civ_mul(G_v, Gb_v), civ_sub(one_c, eta))
                        t2a = civ_mul(civ_mul(H_eb2, civ_div(oBz, oBx)), civ_sq(G_v))
                        t2b = civ_mul(civ_mul(Hb_e2, civ_div(oBx, oBz)), civ_sq(Gb_v))
                        dens = civ_div_int(civ_add(t1, civ_div_int(civ_add(t2a, t2b), 2)), 2)
                        return civ_mul(civ_mul(dens, jac_x), r)
                    end

                    function eval_xy_abs_ub(px, zy::CIv)::BigFloat
                        dr, e, eb, H_eb2, Hb_e2, jac_x, e_abs_ub, eb_abs_ub = px
                        r = civ_add(rad_c, civ_mul(dr, civ_add(one_c, zy)))
                        xi = civ_mul(r, e); ze = civ_mul(r, eb)
                        G_v = civ_sub(civ_div(one_c, civ_sub(p, xi)), civ_div(pb, civ_sub(one_c, civ_mul(pb, xi))))
                        Gb_v = civ_sub(civ_div(one_c, civ_sub(pb, ze)), civ_div(p, civ_sub(one_c, civ_mul(p, ze))))
                        a_r = civ_abs(r)
                        a_xi = iv_mul(a_r, e_abs_ub); a_ze = iv_mul(a_r, eb_abs_ub)
                        a_G = civ_abs(G_v); a_Gb = civ_abs(Gb_v)
                        Bx_ub = iv_mul(iv_abs(a1), iv_pow_int(iv_div(a_xi, rm), 12))
                        Bz_ub = iv_mul(iv_abs(a1), iv_pow_int(iv_div(a_ze, rm), 12))
                        require_cond(Bx_ub.hi < BigFloat(1) && Bz_ub.hi < BigFloat(1), "$name: |Bx| or |Bz| >= 1 on box")
                        r2_ub = iv_sq(a_r)
                        eta_ub = iv_add(iv_mul(ce1, iv_pow_int(iv_div(r2_ub, rm2), 6)), iv_mul(ce2, iv_pow_int(r2_ub, 12)))
                        rat1 = iv_div(iv_add(one_iv, Bz_ub), iv_sub(one_iv, Bx_ub))
                        rat2 = iv_div(iv_add(one_iv, Bx_ub), iv_sub(one_iv, Bz_ub))
                        t1 = iv_mul(iv_mul(a_G, a_Gb), iv_add(one_iv, eta_ub))
                        t2a = iv_mul(iv_mul(civ_abs(H_eb2), rat1), iv_sq(a_G))
                        t2b = iv_mul(iv_mul(civ_abs(Hb_e2), rat2), iv_sq(a_Gb))
                        dens_ub = iv_div_int(iv_add(t1, iv_div_int(iv_add(t2a, t2b), 2)), 2)
                        return iv_mul(iv_mul(dens_ub, civ_abs(jac_x)), a_r).hi
                    end

                    qval = zero_c
                    for (xk, wk) in gl_pairs
                        px = prep_x(CIv(xk, zero_iv))
                        row_acc = zero_c
                        for (yk, wl) in gl_pairs
                            row_acc = civ_add(row_acc, civ_scale(eval_xy(px, CIv(yk, zero_iv)), wl))
                        end
                        qval = civ_add(qval, civ_scale(row_acc, wk))
                    end
                    require_cond(iv_abs(qval.im).hi < im_tol, "$name: kite GL imag residual too large")

                    M_hi = BigFloat(0)
                    for zx in e_boxes
                        px = prep_x(zx)
                        for zy in e_boxes
                            ab = eval_xy_abs_ub(px, zy)
                            if ab > M_hi; M_hi = ab; end
                        end
                    end
                    err_q = iv_mul(gl_err_prefac, Iv(BigFloat(0), M_hi)).hi
                    sub_xk = iv_add(sub_xk, iv_add(qval.re, Iv(-err_q, err_q)))
                end
            end
        end
        XK_tot = iv_add(XK_tot, iv_mul_int(sub_xk, mult))
    end

    # 9. Final certified upper bounds on log k and B
    eg = iv_mul(iv_mul(eps_g_max, radius), iv_sqrt(iv_nd(ndisk, 2)))
    sW = iv_sqrt(W)
    sW_eg = iv_add(sW, eg)
    err_x = iv_add(iv_mul(iv_add(iv_mul_int(sW, 2), eg), eg), iv_div_int(iv_mul(es, iv_sq(sW_eg)), 2))
    err_b = iv_add(iv_mul(iv_add(inv_d, t_bb_half), iv_add(iv_mul(es, sW_eg), eg)), iv_mul(t_aa_m_bb2, eg))

    Xlower = iv_add(iv_sub(X0_tot, err_x), XK_tot)
    Eterm = iv_div(iv_sub(E0_tot, iv_mul_int(iv_mul(err_b, iv_sqrt(E0_tot)), 2)), norm_L)
    coef = iv_sub(iv_sub(iv_mul(aa, W), iv_mul(bb, Xlower)), Eterm)
    logk = iv_add(iv_neg(iv_div(iv_mul_int(iv_mul(t_iv, qlow), 6), d_iv)), iv_mul(t2, coef))
    B_iv = iv_mul(A_AG, iv_exp(logk))

    tgt_logk_iv = iv_rat(target_logk_fr)
    tgt_B_iv = iv_rat(target_B_fr)
    require_cond(logk.hi < tgt_logk_iv.lo, "Certified log k failed to beat target_logk")
    require_cond(B_iv.hi < tgt_B_iv.lo, "Certified Bloch B failed to beat target_B")
    return (ndisk=ndisk, target_logk=target_logk_fr, target_B=target_B_fr)
end

function nc1_c57a(c); c["bogus_extra"] = BigInt(1); end
function nc2_c57a(c); c["radius"] = "56378/100000"; end
function nc3_c57a(c); c["vertices"][1]["data"][1][2] = BigInt(6); end
function nc4_c57a(c); c["vertices"][2]["name"] = c["vertices"][1]["name"]; end
function nc5_c57a(c); pop!(c["vertices"]); end
function nc6_c57a(c)
    p = parse_rat(c["kite_gl_nodes"][1], "n") + (BigInt(1) // (BigInt(10) ^ 20))
    c["kite_gl_nodes"][1] = "$(numerator(p))/$(denominator(p))"
end
function nc7_c57a(c)
    w = parse_rat(c["kite_gl_weights"][1], "w") + (BigInt(1) // (BigInt(10) ^ 10))
    c["kite_gl_weights"][1] = "$(numerator(w))/$(denominator(w))"
end
function nc8_c57a(c); c["target_logk"] = "-11200/1000000000"; end

function main()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c57a_ub_cert.json")
    raw = parse_json_strict(read(cert_path, String))
    res = verify_cert(raw)
    println("ENGINE 2 (JULIA PURE-STDLIB, 192-BIT OUTWARD MPFR, ZERO-FLOAT) PASS: C_57a UB (WR #60)")
    println("  Orbits         : 27 Gu+NW strip orbits ($(res.ndisk) hyperbolic disks & kites)")
    println("  Certified logk : log k < $(res.target_logk)")
    println("  Certified UB   : C_57a < $(res.target_B) < [NW2026-57a] 4718564447//10000000000")

    controls = [
        ("NC1_unknown_root_key", nc1_c57a),
        ("NC2_radius_exceeds_rm", nc2_c57a),
        ("NC3_tampered_vertex_strip_data", nc3_c57a),
        ("NC4_duplicate_vertex", nc4_c57a),
        ("NC5_missing_vertex", nc5_c57a),
        ("NC6_forged_gl_node", nc6_c57a),
        ("NC7_forged_gl_weight", nc7_c57a),
        ("NC8_overclaimed_target_logk", nc8_c57a),
    ]
    rej = 0
    for (idx, (label, mut)) in enumerate(controls)
        forged = deepcopy(raw)
        mut(forged)
        rejected = false
        reason = ""
        try
            verify_cert(forged)
        catch e
            if e isa CertRejectError
                rejected = true
                reason = e.msg
            else
                rethrow(e)
            end
        end
        require_cond(rejected, "NEGATIVE CONTROL FAILED (accepted forged cert): $label")
        rej += 1
        println("  [NC PASS $idx/$(length(controls))] $label -> REJECTED ($reason)")
    end
    println("  Negative ctrls : $rej/$(length(controls)) forged certificates REJECTED")
end

main()
