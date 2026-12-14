# ==============================================================================
# ENGINE 1: STANDALONE JULIA + NATIVE C GMP (Rational{BigInt}) + NATIVE C MPFR
# 96-BIT DIRECTED-ROUNDING INTERVAL ARITHMETIC (MPFRRoundDown / MPFRRoundUp)
# for World Record #4: C_{82a} LOWER BOUND (Zhang-Zagier height essential minimum)
#
# Zero external packages! Zero wrapping! Multi-threaded (JULIA_NUM_THREADS=2)!
#   1. Exact GMP Rational{BigInt} checks: t > 0, c_j >= 0, primitive Q_j, |p_m|^2 < 1, B < 1
#   2. Rigorous 96-bit MPFR outward-rounded interval arithmetic for I00 and Bernstein-CC I01
#   3. Rigorous 96-bit MPFR exact-bracketed caps + parallel Taylor-3 / monotonicity bisection
#      for global min G over [0, pi], using order-3 complex jet arithmetic (CJet3) for
#      polynomials & Poisson poles and zero-wrapping polar formulas for all 1,200 trig modes!
#   4. Zagier 2-polynomial benchmark + 4/4 adversarial negative controls
# ==============================================================================

using SHA
using Printf

const PREC_BITS = 96
setprecision(BigFloat, PREC_BITS)

const LIBMPFR = Base.MPFR.libmpfr
const RNDD = Int32(Base.MPFR.MPFRRoundDown)
const RNDU = Int32(Base.MPFR.MPFRRoundUp)

mpfr_add!(z::BigFloat, x::BigFloat, y::BigFloat, r::Int32) =
    (ccall((:mpfr_add, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Int32), z, x, y, r); z)
mpfr_sub!(z::BigFloat, x::BigFloat, y::BigFloat, r::Int32) =
    (ccall((:mpfr_sub, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Int32), z, x, y, r); z)
mpfr_mul!(z::BigFloat, x::BigFloat, y::BigFloat, r::Int32) =
    (ccall((:mpfr_mul, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Int32), z, x, y, r); z)
mpfr_mul_si!(z::BigFloat, x::BigFloat, k::Clong, r::Int32) =
    (ccall((:mpfr_mul_si, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigFloat}, Clong, Int32), z, x, k, r); z)
mpfr_div!(z::BigFloat, x::BigFloat, y::BigFloat, r::Int32) =
    (ccall((:mpfr_div, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Int32), z, x, y, r); z)
mpfr_sqrt!(z::BigFloat, x::BigFloat, r::Int32) =
    (ccall((:mpfr_sqrt, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigFloat}, Int32), z, x, r); z)
mpfr_log!(z::BigFloat, x::BigFloat, r::Int32) =
    (ccall((:mpfr_log, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigFloat}, Int32), z, x, r); z)
mpfr_exp!(z::BigFloat, x::BigFloat, r::Int32) =
    (ccall((:mpfr_exp, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigFloat}, Int32), z, x, r); z)
mpfr_cos!(z::BigFloat, x::BigFloat, r::Int32) =
    (ccall((:mpfr_cos, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigFloat}, Int32), z, x, r); z)
mpfr_sin!(z::BigFloat, x::BigFloat, r::Int32) =
    (ccall((:mpfr_sin, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigFloat}, Int32), z, x, r); z)
mpfr_atan!(z::BigFloat, x::BigFloat, r::Int32) =
    (ccall((:mpfr_atan, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigFloat}, Int32), z, x, r); z)
mpfr_set!(z::BigFloat, x::BigFloat, r::Int32) =
    (ccall((:mpfr_set, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigFloat}, Int32), z, x, r); z)
mpfr_set_si!(z::BigFloat, v::Clong, r::Int32) =
    (ccall((:mpfr_set_si, LIBMPFR), Int32, (Ref{BigFloat}, Clong, Int32), z, v, r); z)
mpfr_const_pi!(z::BigFloat, r::Int32) =
    (ccall((:mpfr_const_pi, LIBMPFR), Int32, (Ref{BigFloat}, Int32), z, r); z)

bf_add(x::BigFloat, y::BigFloat, r::Int32) = mpfr_add!(BigFloat(), x, y, r)
bf_sub(x::BigFloat, y::BigFloat, r::Int32) = mpfr_sub!(BigFloat(), x, y, r)
bf_mul(x::BigFloat, y::BigFloat, r::Int32) = mpfr_mul!(BigFloat(), x, y, r)
bf_div(x::BigFloat, y::BigFloat, r::Int32) = mpfr_div!(BigFloat(), x, y, r)
bf_sqrt(x::BigFloat, r::Int32) = mpfr_sqrt!(BigFloat(), x, r)
bf_log(x::BigFloat, r::Int32) = mpfr_log!(BigFloat(), x, r)
bf_exp(x::BigFloat, r::Int32) = mpfr_exp!(BigFloat(), x, r)
bf_cos(x::BigFloat, r::Int32) = mpfr_cos!(BigFloat(), x, r)
bf_atan(x::BigFloat, r::Int32) = mpfr_atan!(BigFloat(), x, r)

struct Iv
    lo::BigFloat
    hi::BigFloat
end

function iv_int(n::Integer)
    if n isa BigInt
        lo = BigFloat(); hi = BigFloat()
        ccall((:mpfr_set_z, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigInt}, Int32), lo, n, RNDD)
        ccall((:mpfr_set_z, LIBMPFR), Int32, (Ref{BigFloat}, Ref{BigInt}, Int32), hi, n, RNDU)
        return Iv(lo, hi)
    end
    b = BigFloat(n)
    return Iv(b, copy(b))
end

iv_rat(q::Rational{BigInt}) = iv_div(iv_int(numerator(q)), iv_int(denominator(q)))
iv_f64(x::Float64) = Iv(BigFloat(x), BigFloat(x))
iv_lo_pt(a::Iv) = Iv(a.lo, a.lo)
iv_hi_pt(a::Iv) = Iv(a.hi, a.hi)
iv_span(a::Iv, b::Iv) = Iv(min(a.lo, b.lo), max(a.hi, b.hi))
iv_abs_ub(a::Iv) = (v = max(abs(a.lo), abs(a.hi)); Iv(v, v))

const BF_ZERO  = BigFloat(0)
const BF_ONE   = BigFloat(1)
const BF_NEG1  = BigFloat(-1)
const IV_ZERO  = iv_int(0)
const IV_ONE   = iv_int(1)
const IV_TWO   = iv_int(2)
const IV_THREE = iv_int(3)
const IV_SIX   = iv_int(6)
const PI_IV    = Iv(mpfr_const_pi!(BigFloat(), RNDD), mpfr_const_pi!(BigFloat(), RNDU))

iv_neg(a::Iv) = Iv(-a.hi, -a.lo)
iv_add(a::Iv, b::Iv) = Iv(bf_add(a.lo, b.lo, RNDD), bf_add(a.hi, b.hi, RNDU))
iv_sub(a::Iv, b::Iv) = Iv(bf_sub(a.lo, b.hi, RNDD), bf_sub(a.hi, b.lo, RNDU))

function iv_mul(a::Iv, b::Iv)
    p1d = bf_mul(a.lo, b.lo, RNDD); p2d = bf_mul(a.lo, b.hi, RNDD)
    p3d = bf_mul(a.hi, b.lo, RNDD); p4d = bf_mul(a.hi, b.hi, RNDD)
    p1u = bf_mul(a.lo, b.lo, RNDU); p2u = bf_mul(a.lo, b.hi, RNDU)
    p3u = bf_mul(a.hi, b.lo, RNDU); p4u = bf_mul(a.hi, b.hi, RNDU)
    return Iv(min(p1d, p2d, p3d, p4d), max(p1u, p2u, p3u, p4u))
end

function iv_sq(a::Iv)
    if a.lo <= 0 && a.hi >= 0
        u = max(bf_mul(a.lo, a.lo, RNDU), bf_mul(a.hi, a.hi, RNDU))
        return Iv(BigFloat(0), u)
    else
        d1 = bf_mul(a.lo, a.lo, RNDD); d2 = bf_mul(a.hi, a.hi, RNDD)
        u1 = bf_mul(a.lo, a.lo, RNDU); u2 = bf_mul(a.hi, a.hi, RNDU)
        return Iv(min(d1, d2), max(u1, u2))
    end
end

function iv_div(a::Iv, b::Iv)
    (b.lo <= 0 && b.hi >= 0) && throw(DivideError())
    q1d = bf_div(a.lo, b.lo, RNDD); q2d = bf_div(a.lo, b.hi, RNDD)
    q3d = bf_div(a.hi, b.lo, RNDD); q4d = bf_div(a.hi, b.hi, RNDD)
    q1u = bf_div(a.lo, b.lo, RNDU); q2u = bf_div(a.lo, b.hi, RNDU)
    q3u = bf_div(a.hi, b.lo, RNDU); q4u = bf_div(a.hi, b.hi, RNDU)
    return Iv(min(q1d, q2d, q3d, q4d), max(q1u, q2u, q3u, q4u))
end

function iv_sqrt(a::Iv)
    a.lo >= 0 || throw(DomainError(a.lo, "iv_sqrt negative"))
    return Iv(bf_sqrt(a.lo, RNDD), bf_sqrt(a.hi, RNDU))
end

function iv_log(a::Iv)
    a.lo > 0 || throw(DomainError(a.lo, "iv_log non-positive"))
    return Iv(bf_log(a.lo, RNDD), bf_log(a.hi, RNDU))
end

iv_exp(a::Iv)  = Iv(bf_exp(a.lo, RNDD), bf_exp(a.hi, RNDU))
iv_atan(a::Iv) = Iv(bf_atan(a.lo, RNDD), bf_atan(a.hi, RNDU))
iv_cosh(a::Iv) = iv_div(iv_add(iv_exp(a), iv_exp(iv_neg(a))), IV_TWO)
iv_sinh(a::Iv) = iv_div(iv_sub(iv_exp(a), iv_exp(iv_neg(a))), IV_TWO)

const PI_HALF_IV = iv_div(PI_IV, IV_TWO)
const TWO_PI_IV  = iv_mul(IV_TWO, PI_IV)
const PI3_IV     = iv_div(PI_IV, IV_THREE)

function iv_cos(a::Iv)
    if bf_sub(a.hi, a.lo, RNDU) >= TWO_PI_IV.lo
        return Iv(BigFloat(-1), BigFloat(1))
    end
    c_lo = min(bf_cos(a.lo, RNDD), bf_cos(a.hi, RNDD))
    c_hi = max(bf_cos(a.lo, RNDU), bf_cos(a.hi, RNDU))
    m_start = floor(Int, Float64(a.lo / PI_IV.hi)) - 1
    m_end   = ceil(Int,  Float64(a.hi / PI_IV.lo)) + 1
    for m in m_start:m_end
        mpi = iv_mul(iv_int(m), PI_IV)
        if !(mpi.hi < a.lo || mpi.lo > a.hi)
            if iseven(m); c_hi = BigFloat(1); else; c_lo = BigFloat(-1); end
        end
    end
    return Iv(max(BigFloat(-1), c_lo), min(BigFloat(1), c_hi))
end

iv_sin(a::Iv) = iv_cos(iv_sub(a, PI_HALF_IV))

function iv_pow_pos(a::Iv, n::Int)
    res = IV_ONE; base = a; e = n
    while e > 0
        if (e & 1) == 1; res = iv_mul(res, base); end
        e >>= 1
        if e > 0; base = iv_mul(base, base); end
    end
    return res
end

# Thread-local zero-alloc scratch registers
mutable struct PolarScratch
    argl::BigFloat; argh::BigFloat; wu::BigFloat
    c1l::BigFloat; c1h::BigFloat; c2l::BigFloat; c2h::BigFloat
    s1l::BigFloat; s1h::BigFloat; s2l::BigFloat; s2h::BigFloat
    c3l::BigFloat; c3h::BigFloat
    rkl::BigFloat; rkh::BigFloat; rdl::BigFloat; rdh::BigFloat
    rpl::BigFloat; rph::BigFloat; rp2l::BigFloat; rp2h::BigFloat
    t1l::BigFloat; t1h::BigFloat; t2l::BigFloat; t2h::BigFloat
    t3l::BigFloat; t3h::BigFloat
    p1d::BigFloat; p2d::BigFloat; p3d::BigFloat; p4d::BigFloat
    p1u::BigFloat; p2u::BigFloat; p3u::BigFloat; p4u::BigFloat
    acc1l::BigFloat; acc1h::BigFloat; acc2l::BigFloat; acc2h::BigFloat
    acc3l::BigFloat; acc3h::BigFloat
end

function PolarScratch()
    z() = BigFloat(0)
    return PolarScratch(
        z(),z(),z(), z(),z(),z(),z(), z(),z(),z(),z(), z(),z(),
        z(),z(),z(),z(), z(),z(),z(),z(), z(),z(),z(),z(), z(),z(),
        z(),z(),z(),z(), z(),z(),z(),z(), z(),z(),z(),z(), z(),z()
    )
end

function cos_lip!(ol::BigFloat, oh::BigFloat, al::BigFloat, ah::BigFloat, wu::BigFloat)
    mpfr_sub!(wu, ah, al, RNDU)
    mpfr_cos!(ol, al, RNDD); mpfr_sub!(ol, ol, wu, RNDD)
    mpfr_cos!(oh, al, RNDU); mpfr_add!(oh, oh, wu, RNDU)
    if ol < BF_NEG1; mpfr_set!(ol, BF_NEG1, RNDD); end
    if oh > BF_ONE;  mpfr_set!(oh, BF_ONE, RNDU);  end
end

function sin_lip!(ol::BigFloat, oh::BigFloat, al::BigFloat, ah::BigFloat, wu::BigFloat)
    mpfr_sub!(wu, ah, al, RNDU)
    mpfr_sin!(ol, al, RNDD); mpfr_sub!(ol, ol, wu, RNDD)
    mpfr_sin!(oh, al, RNDU); mpfr_add!(oh, oh, wu, RNDU)
    if ol < BF_NEG1; mpfr_set!(ol, BF_NEG1, RNDD); end
    if oh > BF_ONE;  mpfr_set!(oh, BF_ONE, RNDU);  end
end

function mul_pos_ip!(ol::BigFloat, oh::BigFloat, pl::BigFloat, ph::BigFloat, bl::BigFloat, bh::BigFloat)
    if bl >= 0
        mpfr_mul!(ol, pl, bl, RNDD); mpfr_mul!(oh, ph, bh, RNDU)
    elseif bh <= 0
        mpfr_mul!(ol, ph, bl, RNDD); mpfr_mul!(oh, pl, bh, RNDU)
    else
        mpfr_mul!(ol, ph, bl, RNDD); mpfr_mul!(oh, ph, bh, RNDU)
    end
end

function mul_ip!(ol::BigFloat, oh::BigFloat, al::BigFloat, ah::BigFloat, bl::BigFloat, bh::BigFloat, s::PolarScratch)
    mpfr_mul!(s.p1d, al, bl, RNDD); mpfr_mul!(s.p2d, al, bh, RNDD)
    mpfr_mul!(s.p3d, ah, bl, RNDD); mpfr_mul!(s.p4d, ah, bh, RNDD)
    mpfr_mul!(s.p1u, al, bl, RNDU); mpfr_mul!(s.p2u, al, bh, RNDU)
    mpfr_mul!(s.p3u, ah, bl, RNDU); mpfr_mul!(s.p4u, ah, bh, RNDU)
    ml = s.p1d
    if s.p2d < ml; ml = s.p2d; end
    if s.p3d < ml; ml = s.p3d; end
    if s.p4d < ml; ml = s.p4d; end
    mpfr_set!(ol, ml, RNDD)
    mh = s.p1u
    if s.p2u > mh; mh = s.p2u; end
    if s.p3u > mh; mh = s.p3u; end
    if s.p4u > mh; mh = s.p4u; end
    mpfr_set!(oh, mh, RNDU)
end

# ==================== MINIMAL SAFE JSON PARSER ====================
struct JsonParser
    s::String
    pos::Ref{Int}
end

function skip_ws!(p::JsonParser)
    n = ncodeunits(p.s)
    while p.pos[] <= n
        c = codeunit(p.s, p.pos[])
        if c == 0x20 || c == 0x0a || c == 0x0d || c == 0x09; p.pos[] += 1; else; break; end
    end
end

function parse_json_str!(p::JsonParser)
    @assert codeunit(p.s, p.pos[]) == UInt8('"'); p.pos[] += 1
    buf = IOBuffer()
    while true
        c = codeunit(p.s, p.pos[]); p.pos[] += 1
        if c == UInt8('"'); return String(take!(buf))
        elseif c == UInt8('\\'); e = codeunit(p.s, p.pos[]); p.pos[] += 1; write(buf, e)
        else; write(buf, c); end
    end
end

function parse_json_val!(p::JsonParser)
    skip_ws!(p)
    c = codeunit(p.s, p.pos[])
    if c == UInt8('{')
        p.pos[] += 1; d = Dict{String, Any}(); skip_ws!(p)
        if codeunit(p.s, p.pos[]) == UInt8('}'); p.pos[] += 1; return d; end
        while true
            skip_ws!(p); k = parse_json_str!(p); skip_ws!(p)
            @assert codeunit(p.s, p.pos[]) == UInt8(':'); p.pos[] += 1
            d[k] = parse_json_val!(p); skip_ws!(p)
            ch = codeunit(p.s, p.pos[]); p.pos[] += 1
            ch == UInt8('}') && return d
            @assert ch == UInt8(',')
        end
    elseif c == UInt8('[')
        p.pos[] += 1; arr = Any[]; skip_ws!(p)
        if codeunit(p.s, p.pos[]) == UInt8(']'); p.pos[] += 1; return arr; end
        while true
            push!(arr, parse_json_val!(p)); skip_ws!(p)
            ch = codeunit(p.s, p.pos[]); p.pos[] += 1
            ch == UInt8(']') && return arr
            @assert ch == UInt8(',')
        end
    elseif c == UInt8('"'); return parse_json_str!(p)
    elseif c == UInt8('t'); p.pos[] += 4; return true
    elseif c == UInt8('f'); p.pos[] += 5; return false
    elseif c == UInt8('n'); p.pos[] += 4; return nothing
    else
        start = p.pos[]; n = ncodeunits(p.s)
        while p.pos[] <= n
            ch = codeunit(p.s, p.pos[])
            if (ch >= UInt8('0') && ch <= UInt8('9')) || ch == UInt8('-') || ch == UInt8('+') || ch == UInt8('.') || ch == UInt8('e') || ch == UInt8('E')
                p.pos[] += 1
            else; break; end
        end
        tok = SubString(p.s, start, p.pos[] - 1)
        return (occursin('.', tok) || occursin('e', tok) || occursin('E', tok)) ? parse(Float64, tok) : parse(Int64, tok)
    end
end

parse_json_file(path::String) = parse_json_val!(JsonParser(read(path, String), Ref(1)))

function parse_rat(s::String)::Rational{BigInt}
    parts = split(strip(s), '/')
    if length(parts) == 1
        return Rational{BigInt}(parse(BigInt, parts[1]), BigInt(1))
    elseif length(parts) == 2
        den = parse(BigInt, parts[2]); den > 0 || error("Bad den in $s")
        return Rational{BigInt}(parse(BigInt, parts[1]), den)
    else; error("Malformed rational: $s"); end
end

# ==================== CLENSHAW-CURTIS + BERNSTEIN ELLIPSE ====================
const CC_CACHE = Dict{Int, Tuple{Int, Vector{Iv}, Vector{Iv}, Iv}}()

function get_cc(n_req::Int)
    allowed = (16, 32, 48, 64, 96, 128, 160, 192, 256, 320)
    n_use = allowed[end]
    for a in allowed
        if a >= n_req; n_use = a; break; end
    end
    haskey(CC_CACHE, n_use) && return CC_CACHE[n_use]
    half = n_use ÷ 2; two_n = 2 * n_use
    cos_tab = [iv_cos(iv_div(iv_mul(PI_IV, iv_int(k)), iv_int(n_use))) for k in 0:(two_n - 1)]
    xs = [cos_tab[j + 1] for j in 0:n_use]
    coeffs = [iv_div(iv_int(m == half ? 1 : 2), iv_int(4 * m * m - 1)) for m in 1:half]
    ws = Vector{Iv}(undef, n_use + 1)
    W1 = IV_ZERO
    for j in 0:n_use
        cj = (j == 0 || j == n_use) ? IV_ONE : IV_TWO
        s = IV_ZERO; step = (2 * j) % two_n; idx = 0
        for m in 1:half
            idx += step
            if idx >= two_n; idx -= two_n; end
            s = iv_add(s, iv_mul(coeffs[m], cos_tab[idx + 1]))
        end
        wj = iv_mul(iv_div(cj, iv_int(n_use)), iv_sub(IV_ONE, s))
        ws[j + 1] = wj
        W1 = iv_add(W1, iv_abs_ub(wj))
    end
    entry = (n_use, xs, ws, iv_hi_pt(W1))
    CC_CACHE[n_use] = entry
    return entry
end

function eval_f0_U1_pt(th::Iv, is_inner::Bool, t_iv::Iv,
                       a_lo::Vector{BigFloat}, a_hi::Vector{BigFloat},
                       a2k_lo::Vector{BigFloat}, a2k_hi::Vector{BigFloat},
                       p_re::Vector{Iv}, p_im::Vector{Iv}, p_r2::Vector{Iv}, b_iv::Vector{Iv},
                       sc::PolarScratch)
    c1 = iv_cos(th); s1 = iv_sin(th)
    two_s = iv_mul(IV_TWO, iv_sin(iv_div(th, IV_TWO)))
    if is_inner
        rho = Iv(max(BigFloat(0), two_s.lo), max(BigFloat(0), two_s.hi))
        phi = iv_div(iv_sub(th, PI_IV), IV_TWO)
        g0 = IV_ZERO
    else
        rho = iv_div(IV_ONE, two_s)
        phi = iv_div(iv_sub(PI_IV, th), IV_TWO)
        g0 = iv_log(two_s)
    end
    half_t = iv_div(t_iv, IV_TWO)
    f0_init = half_t; u1_init = iv_mul(half_t, g0)
    mpfr_set!(sc.acc1l, f0_init.lo, RNDD); mpfr_set!(sc.acc1h, f0_init.hi, RNDU)
    mpfr_set!(sc.acc2l, u1_init.lo, RNDD); mpfr_set!(sc.acc2h, u1_init.hi, RNDU)

    K = length(a_lo)
    if K > 0
        mpfr_set_si!(sc.rkl, Clong(1), RNDD); mpfr_set_si!(sc.rkh, Clong(1), RNDU)
        @inbounds for k in 1:K
            ck = Clong(k)
            mpfr_mul!(sc.rkl, sc.rkl, rho.lo, RNDD); mpfr_mul!(sc.rkh, sc.rkh, rho.hi, RNDU)
            mpfr_mul_si!(sc.argl, th.lo, ck, RNDD); mpfr_mul_si!(sc.argh, th.hi, ck, RNDU)
            cos_lip!(sc.c1l, sc.c1h, sc.argl, sc.argh, sc.wu)
            mul_ip!(sc.t1l, sc.t1h, a_lo[k], a_hi[k], sc.c1l, sc.c1h, sc)
            mpfr_add!(sc.acc1l, sc.acc1l, sc.t1l, RNDD); mpfr_add!(sc.acc1h, sc.acc1h, sc.t1h, RNDU)

            mpfr_mul_si!(sc.argl, phi.lo, ck, RNDD); mpfr_mul_si!(sc.argh, phi.hi, ck, RNDU)
            cos_lip!(sc.c2l, sc.c2h, sc.argl, sc.argh, sc.wu)
            mul_pos_ip!(sc.t1l, sc.t1h, sc.rkl, sc.rkh, sc.c2l, sc.c2h)
            mul_ip!(sc.t2l, sc.t2h, a2k_lo[k], a2k_hi[k], sc.t1l, sc.t1h, sc)
            mpfr_sub!(sc.acc2l, sc.acc2l, sc.t2h, RNDD); mpfr_sub!(sc.acc2h, sc.acc2h, sc.t2l, RNDU)
        end
    end

    f0 = Iv(copy(sc.acc1l), copy(sc.acc1h))
    u1 = Iv(copy(sc.acc2l), copy(sc.acc2h))
    cphi = iv_cos(phi); sphi = iv_sin(phi)
    u_re = iv_mul(rho, cphi); u_im = iv_mul(rho, sphi)

    for m in eachindex(b_iv)
        bm = b_iv[m]; xr = p_re[m]; yi = p_im[m]; r2 = p_r2[m]
        omr2 = iv_sub(IV_ONE, r2)
        d1 = iv_add(iv_sq(iv_sub(c1, xr)), iv_sq(iv_sub(s1, yi)))
        d2 = iv_add(iv_sq(iv_sub(c1, xr)), iv_sq(iv_add(s1, yi)))
        pm = iv_div(iv_sub(iv_add(iv_div(omr2, d1), iv_div(omr2, d2)), IV_TWO), IV_TWO)
        f0 = iv_add(f0, iv_mul(bm, pm))

        a1r = iv_add(iv_sub(IV_ONE, iv_mul(xr, u_re)), iv_mul(yi, u_im))
        a1i = iv_neg(iv_add(iv_mul(xr, u_im), iv_mul(yi, u_re)))
        a2r = iv_sub(iv_sub(IV_ONE, iv_mul(xr, u_re)), iv_mul(yi, u_im))
        a2i = iv_neg(iv_sub(iv_mul(xr, u_im), iv_mul(yi, u_re)))
        upm = iv_div(iv_add(iv_log(iv_add(iv_sq(a1r), iv_sq(a1i))),
                            iv_log(iv_add(iv_sq(a2r), iv_sq(a2i)))), iv_int(4))
        u1 = iv_add(u1, iv_mul(bm, upm))
    end
    return f0, u1
end

function iv_cabs_ub(re::Iv, im::Iv)
    r2 = iv_add(iv_sq(re), iv_sq(im))
    return iv_hi_pt(iv_sqrt(iv_hi_pt(r2)))
end

function iv_cabs_lb(re::Iv, im::Iv)
    r2 = iv_add(iv_sq(re), iv_sq(im))
    r2.lo <= 0 && return IV_ZERO
    return iv_lo_pt(iv_sqrt(iv_lo_pt(r2)))
end

function bound_F_on_rect(x_lo::Iv, x_hi::Iv, y_max::Iv, is_inner::Bool,
                         t_iv::Iv, a_abs::Vector{Iv},
                         p_re::Vector{Iv}, p_im::Vector{Iv}, p_r::Vector{Iv}, p_r2::Vector{Iv},
                         b_abs::Vector{Iv}; n_sub_x::Int=4)
    y_iv = Iv(-y_max.hi, y_max.hi)
    e_my = iv_exp(iv_neg(y_iv)); e_py = iv_exp(y_iv)

    f0_trig_ub = iv_hi_pt(iv_div(t_iv, IV_TWO))
    for (k, ak) in enumerate(a_abs)
        chk = iv_cosh(iv_mul(iv_int(k), y_max))
        f0_trig_ub = iv_hi_pt(iv_add(f0_trig_ub, iv_mul(ak, chk)))
    end

    M_max = IV_ZERO
    dx = iv_div(iv_sub(x_hi, x_lo), iv_int(n_sub_x))
    for idx in 0:(n_sub_x - 1)
        xa = iv_add(x_lo, iv_mul(iv_int(idx), dx))
        xb = (idx == n_sub_x - 1) ? x_hi : iv_add(x_lo, iv_mul(iv_int(idx + 1), dx))
        x_iv = Iv(xa.lo, xb.hi)
        cx = iv_cos(x_iv); sx = iv_sin(x_iv)
        ep_re = iv_mul(e_my, cx); ep_im = iv_mul(e_my, sx)
        em_re = iv_mul(e_py, cx); em_im = iv_neg(iv_mul(e_py, sx))

        f0_ub = f0_trig_ub
        for m in eachindex(b_abs)
            xr = p_re[m]; yi = p_im[m]; omr2 = iv_hi_pt(iv_sub(IV_ONE, p_r2[m]))
            d1a = iv_cabs_lb(iv_sub(ep_re, xr), iv_sub(ep_im, yi))
            d1b = iv_cabs_lb(iv_sub(em_re, xr), iv_add(em_im, yi))
            d2a = iv_cabs_lb(iv_sub(ep_re, xr), iv_add(ep_im, yi))
            d2b = iv_cabs_lb(iv_sub(em_re, xr), iv_sub(em_im, yi))
            (d1a.lo > 0 && d1b.lo > 0 && d2a.lo > 0 && d2b.lo > 0) || error("Holomorphicity failed f0 pole $m")
            pm_ub = iv_hi_pt(iv_div(iv_add(iv_add(iv_div(omr2, iv_mul(d1a, d1b)), iv_div(omr2, iv_mul(d2a, d2b))), IV_TWO), IV_TWO))
            f0_ub = iv_hi_pt(iv_add(f0_ub, iv_mul(b_abs[m], pm_ub)))
        end

        z1p_re = iv_sub(IV_ONE, ep_re); z1p_im = iv_neg(ep_im)
        z1m_re = iv_sub(IV_ONE, em_re); z1m_im = iv_neg(em_im)
        if is_inner
            r1 = iv_cabs_ub(z1p_re, z1p_im); r2 = iv_cabs_ub(z1m_re, z1m_im)
            Ru = (r1.hi >= r2.hi) ? r1 : r2; g0_ub = IV_ZERO
        else
            d1 = iv_cabs_lb(z1p_re, z1p_im); d2 = iv_cabs_lb(z1m_re, z1m_im)
            (d1.lo > 0 && d2.lo > 0) || error("Holomorphicity failed 1-e^{+-i*z}")
            r1 = iv_div(IV_ONE, d1); r2 = iv_div(IV_ONE, d2)
            Ru = iv_hi_pt(r1.hi >= r2.hi ? r1 : r2)
            hx = iv_div(x_iv, IV_TWO); hy = iv_div(y_iv, IV_TWO)
            s_re = iv_mul(iv_sin(hx), iv_cosh(hy)); s_im = iv_mul(iv_cos(hx), iv_sinh(hy))
            s_re.lo > 0 || error("Holomorphicity failed log(2 sin(z/2))")
            r_lo = iv_lo_pt(iv_mul(IV_TWO, iv_cabs_lb(s_re, s_im)))
            r_hi = iv_hi_pt(iv_mul(IV_TWO, iv_cabs_ub(s_re, s_im)))
            l1 = iv_abs_ub(iv_log(r_lo)); l2 = iv_abs_ub(iv_log(r_hi))
            g0_ub = iv_hi_pt(iv_add(l1.hi >= l2.hi ? l1 : l2, PI_HALF_IV))
        end

        U1_ub = iv_hi_pt(iv_mul(iv_div(t_iv, IV_TWO), g0_ub))
        if !isempty(a_abs)
            Ruk = IV_ONE; s_tr = IV_ZERO
            for (k, ak) in enumerate(a_abs)
                Ruk = iv_hi_pt(iv_mul(Ruk, Ru))
                s_tr = iv_hi_pt(iv_add(s_tr, iv_mul(iv_div(ak, iv_int(2 * k)), Ruk)))
            end
            U1_ub = iv_hi_pt(iv_add(U1_ub, s_tr))
        end
        for m in eachindex(b_abs)
            prod_ub = iv_hi_pt(iv_mul(p_r[m], Ru))
            prod_ub.hi < 1 || error("Holomorphicity failed U_{p_$m}: |p|*Ru >= 1")
            log_ub = iv_hi_pt(iv_neg(iv_log(iv_sub(IV_ONE, prod_ub))))
            U1_ub = iv_hi_pt(iv_add(U1_ub, iv_mul(b_abs[m], log_ub)))
        end
        M_box = iv_hi_pt(iv_mul(f0_ub, U1_ub))
        if M_box.hi > M_max.hi; M_max = M_box; end
    end
    return M_max
end

function certify_I01(t_iv::Iv, a_iv::Vector{Iv}, a_lo::Vector{BigFloat}, a_hi::Vector{BigFloat},
                     a2k_lo::Vector{BigFloat}, a2k_hi::Vector{BigFloat},
                     p_re::Vector{Iv}, p_im::Vector{Iv}, p_r::Vector{Iv}, p_r2::Vector{Iv}, b_iv::Vector{Iv})
    a_abs = [iv_abs_ub(x) for x in a_iv]; b_abs = [iv_abs_ub(x) for x in b_iv]
    pi_f = Float64(PI_IV.lo); pi3_f = Float64(PI3_IV.lo)
    pole_angs = [atan(Float64(p_im[m].lo), Float64(p_re[m].lo)) for m in eachindex(b_iv)]
    pole_dists = [1.0 - Float64(p_r[m].hi) for m in eachindex(b_iv)]
    uniq_angs = Float64[]
    for ang in pole_angs
        all(abs(ang - u) > 1e-4 for u in uniq_angs) && push!(uniq_angs, ang)
    end

    function build_knots(lo_f::Float64, hi_f::Float64)
        pts = Set{Rational{BigInt}}()
        step_c = isempty(a_iv) ? 0.25 : 0.08
        n_c = max(2, ceil(Int, (hi_f - lo_f) / step_c))
        for i in 1:(n_c - 1)
            q = Rational{BigInt}(round(Int64, (lo_f + (hi_f - lo_f) * i / n_c) * 10^6), BigInt(10^6))
            if lo_f + 1e-6 < Float64(q) < hi_f - 1e-6; push!(pts, q); end
        end
        sing_pts = isempty(b_iv) ? Float64[] : vcat(uniq_angs, [pi3_f])
        for sp in sing_pts, d in (0.018, 0.005, 0.0012, 0.0003), sgn in (-1, 0, 1)
            q = Rational{BigInt}(round(Int64, (sp + sgn * d) * 10^6), BigInt(10^6))
            if lo_f + 1e-7 < Float64(q) < hi_f - 1e-7; push!(pts, q); end
        end
        return sort!(collect(pts))
    end

    panels = Tuple{Bool, Iv, Iv, Iv, Iv, Int, Vector{Iv}, Vector{Iv}, Iv}[]
    for (is_inner, lo_iv, hi_iv, lo_f, hi_f) in (
        (true, IV_ZERO, PI3_IV, 0.0, pi3_f),
        (false, PI3_IV, PI_IV, pi3_f, pi_f),
    )
        knots = build_knots(lo_f, hi_f)
        eps = vcat([lo_iv], [iv_rat(q) for q in knots], [hi_iv])
        for idx in 1:(length(eps) - 1)
            a_pt = eps[idx]; b_pt = eps[idx + 1]
            mid = iv_div(iv_add(a_pt, b_pt), IV_TWO)
            h_iv = iv_div(iv_sub(b_pt, a_pt), IV_TWO)
            h_f = Float64(h_iv.hi); mid_f = Float64(mid.lo)
            h_f < 1e-12 && continue

            min_pd = 1.0
            for m in eachindex(b_iv)
                dx_p = max(0.0, abs(mid_f - pole_angs[m]) - h_f)
                dp = hypot(dx_p, pole_dists[m])
                if dp < min_pd; min_pd = dp; end
            end
            dist_pi3 = max(0.0, abs(mid_f - pi3_f) - h_f)
            safe_pi3 = isempty(b_iv) ? (0.1 + 0.35 * dist_pi3) : (0.00022 + 0.40 * dist_pi3)
            cap_y = isempty(a_iv) ? 0.15 : 0.018
            y_max_f = min(cap_y, 0.42 * min_pd, safe_pi3, 0.9 * h_f)
            s_val = y_max_f / h_f
            rho_f = s_val + sqrt(1.0 + s_val * s_val)
            est_logM = (isempty(a_iv) ? 2.0 : 1200.0 * y_max_f) + 6.0
            n_req = ceil(Int, (24.0 + est_logM) / log(rho_f))
            n_cc, xs, ws, W1 = get_cc(n_req)

            rho_iv = iv_f64(rho_f)
            x_rad = iv_hi_pt(iv_mul(h_iv, iv_div(iv_add(rho_iv, iv_div(IV_ONE, rho_iv)), IV_TWO)))
            y_rad = iv_hi_pt(iv_mul(h_iv, iv_div(iv_sub(rho_iv, iv_div(IV_ONE, rho_iv)), IV_TWO)))
            M_ub = bound_F_on_rect(iv_lo_pt(iv_sub(mid, x_rad)), iv_hi_pt(iv_add(mid, x_rad)),
                                   y_rad, is_inner, t_iv, a_abs, p_re, p_im, p_r, p_r2, b_abs; n_sub_x=4)
            err_panel = iv_hi_pt(iv_div(
                iv_mul(iv_mul(iv_sub(b_pt, a_pt), M_ub), iv_add(IV_TWO, W1)),
                iv_mul(iv_pow_pos(rho_iv, n_cc + 1), iv_sub(IV_ONE, iv_div(IV_ONE, rho_iv)))
            ))
            if Float64(err_panel.hi) > 1e-13 && n_cc < 320
                n_req2 = ceil(Int, (log(max(Float64(M_ub.hi), 1.0)) + 34.0) / log(rho_f))
                n_cc, xs, ws, W1 = get_cc(max(n_cc + 32, n_req2))
                err_panel = iv_hi_pt(iv_div(
                    iv_mul(iv_mul(iv_sub(b_pt, a_pt), M_ub), iv_add(IV_TWO, W1)),
                    iv_mul(iv_pow_pos(rho_iv, n_cc + 1), iv_sub(IV_ONE, iv_div(IV_ONE, rho_iv)))
                ))
            end
            push!(panels, (is_inner, mid, h_iv, a_pt, b_pt, n_cc, xs, ws, err_panel))
        end
    end

    np = length(panels)
    p_vals = Vector{Iv}(undef, np)
    scratches = [PolarScratch() for _ in 1:Threads.maxthreadid()]
    Threads.@threads for p_idx in 1:np
        setprecision(BigFloat, PREC_BITS)
        sc = scratches[Threads.threadid()]
        is_inner, mid, h_iv, _, _, n_cc, xs, ws, err_panel = panels[p_idx]
        q_sum = IV_ZERO
        @inbounds for j in 1:(n_cc + 1)
            th = iv_add(mid, iv_mul(h_iv, xs[j]))
            f0_v, u1_v = eval_f0_U1_pt(th, is_inner, t_iv, a_lo, a_hi, a2k_lo, a2k_hi, p_re, p_im, p_r2, b_iv, sc)
            q_sum = iv_add(q_sum, iv_mul(ws[j], iv_mul(f0_v, u1_v)))
        end
        p_vals[p_idx] = iv_add(iv_mul(h_iv, q_sum), Iv(-err_panel.hi, err_panel.hi))
    end

    total_int = IV_ZERO; total_err = IV_ZERO; total_evals = 0
    for p_idx in 1:np
        total_int = iv_add(total_int, p_vals[p_idx])
        total_err = iv_hi_pt(iv_add(total_err, panels[p_idx][9]))
        total_evals += (panels[p_idx][6] + 1)
    end
    return iv_div(total_int, PI_IV), np, total_evals, Float64(iv_div(total_err, PI_IV).hi)
end

# ==================== ORDER-3 COMPLEX JET ARITHMETIC ====================
struct CJet3
    r0::Iv; i0::Iv
    r1::Iv; i1::Iv
    r2::Iv; i2::Iv
    r3::Iv; i3::Iv
end

c_mul(ar::Iv, ai::Iv, br::Iv, bi::Iv) = (iv_sub(iv_mul(ar, br), iv_mul(ai, bi)), iv_add(iv_mul(ar, bi), iv_mul(ai, br)))
function c_div(ar::Iv, ai::Iv, br::Iv, bi::Iv)
    den = iv_add(iv_sq(br), iv_sq(bi))
    return (iv_div(iv_add(iv_mul(ar, br), iv_mul(ai, bi)), den),
            iv_div(iv_sub(iv_mul(ai, br), iv_mul(ar, bi)), den))
end
c_add(ar::Iv, ai::Iv, br::Iv, bi::Iv) = (iv_add(ar, br), iv_add(ai, bi))
c_scale(s::Iv, ar::Iv, ai::Iv) = (iv_mul(s, ar), iv_mul(s, ai))

jet3_const(r::Iv, i::Iv=IV_ZERO) = CJet3(r, i, IV_ZERO, IV_ZERO, IV_ZERO, IV_ZERO, IV_ZERO, IV_ZERO)
jet3_add(A::CJet3, B::CJet3) = CJet3(
    iv_add(A.r0, B.r0), iv_add(A.i0, B.i0), iv_add(A.r1, B.r1), iv_add(A.i1, B.i1),
    iv_add(A.r2, B.r2), iv_add(A.i2, B.i2), iv_add(A.r3, B.r3), iv_add(A.i3, B.i3)
)
jet3_sub(A::CJet3, B::CJet3) = CJet3(
    iv_sub(A.r0, B.r0), iv_sub(A.i0, B.i0), iv_sub(A.r1, B.r1), iv_sub(A.i1, B.i1),
    iv_sub(A.r2, B.r2), iv_sub(A.i2, B.i2), iv_sub(A.r3, B.r3), iv_sub(A.i3, B.i3)
)

function jet3_mul(A::CJet3, B::CJet3)
    v0r, v0i = c_mul(A.r0, A.i0, B.r0, B.i0)
    v1r, v1i = c_add(c_mul(A.r1, A.i1, B.r0, B.i0)..., c_mul(A.r0, A.i0, B.r1, B.i1)...)
    t2a = c_mul(A.r2, A.i2, B.r0, B.i0)
    t2b = c_scale(IV_TWO, c_mul(A.r1, A.i1, B.r1, B.i1)...)
    t2c = c_mul(A.r0, A.i0, B.r2, B.i2)
    v2r = iv_add(iv_add(t2a[1], t2b[1]), t2c[1]); v2i = iv_add(iv_add(t2a[2], t2b[2]), t2c[2])
    t3a = c_mul(A.r3, A.i3, B.r0, B.i0)
    t3b = c_scale(IV_THREE, c_mul(A.r2, A.i2, B.r1, B.i1)...)
    t3c = c_scale(IV_THREE, c_mul(A.r1, A.i1, B.r2, B.i2)...)
    t3d = c_mul(A.r0, A.i0, B.r3, B.i3)
    v3r = iv_add(iv_add(t3a[1], t3b[1]), iv_add(t3c[1], t3d[1]))
    v3i = iv_add(iv_add(t3a[2], t3b[2]), iv_add(t3c[2], t3d[2]))
    return CJet3(v0r, v0i, v1r, v1i, v2r, v2i, v3r, v3i)
end

function jet3_inv(A::CJet3)
    i0r, i0i = c_div(IV_ONE, IV_ZERO, A.r0, A.i0)
    # I1 = -(A1 * I0) * I0
    a1i0 = c_mul(A.r1, A.i1, i0r, i0i)
    p1 = c_mul(a1i0[1], a1i0[2], i0r, i0i)
    i1r = iv_neg(p1[1]); i1i = iv_neg(p1[2])
    # I2 = -(A2 * I0 + 2 * A1 * I1) * I0
    s2 = c_add(c_mul(A.r2, A.i2, i0r, i0i)..., c_scale(IV_TWO, c_mul(A.r1, A.i1, i1r, i1i)...)...)
    p2 = c_mul(s2[1], s2[2], i0r, i0i)
    i2r = iv_neg(p2[1]); i2i = iv_neg(p2[2])
    # I3 = -(A3 * I0 + 3 * A2 * I1 + 3 * A1 * I2) * I0
    s3a = c_mul(A.r3, A.i3, i0r, i0i)
    s3b = c_scale(IV_THREE, c_mul(A.r2, A.i2, i1r, i1i)...)
    s3c = c_scale(IV_THREE, c_mul(A.r1, A.i1, i2r, i2i)...)
    s3r = iv_add(iv_add(s3a[1], s3b[1]), s3c[1]); s3i = iv_add(iv_add(s3a[2], s3b[2]), s3c[2])
    p3 = c_mul(s3r, s3i, i0r, i0i)
    i3r = iv_neg(p3[1]); i3i = iv_neg(p3[2])
    return CJet3(i0r, i0i, i1r, i1i, i2r, i2i, i3r, i3i)
end

function jet3_log_abs(A::CJet3)
    r2 = iv_add(iv_sq(A.r0), iv_sq(A.i0))
    r2.lo > 0 || throw(DivideError())
    val = iv_div(iv_log(r2), IV_TWO)
    I = jet3_inv(A)
    # Q = A' * I: Q0 = A1*I0, Q1 = A2*I0 + A1*I1, Q2 = A3*I0 + 2*A2*I1 + A1*I2
    d1 = c_mul(A.r1, A.i1, I.r0, I.i0)[1]
    d2 = iv_add(c_mul(A.r2, A.i2, I.r0, I.i0)[1], c_mul(A.r1, A.i1, I.r1, I.i1)[1])
    d3 = iv_add(iv_add(c_mul(A.r3, A.i3, I.r0, I.i0)[1],
                       iv_mul(IV_TWO, c_mul(A.r2, A.i2, I.r1, I.i1)[1])),
                c_mul(A.r1, A.i1, I.r2, I.i2)[1])
    return val, d1, d2, d3
end

function jet3_exp_ith(th::Iv)
    c = iv_cos(th); s = iv_sin(th)
    return CJet3(c, s, iv_neg(s), c, iv_neg(c), iv_neg(s), s, iv_neg(c))
end

function eval_poly_jet3(wc::Vector{Int}, w::CJet3)
    res = jet3_const(iv_int(wc[end]))
    for idx in (length(wc) - 1):-1:1
        res = jet3_add(jet3_mul(res, w), jet3_const(iv_int(wc[idx])))
    end
    return res
end

# Zero-wrapping evaluation of G(th), G'(th), G''(th) at a single point th!
function eval_G_G1_G2_pt(th::Iv, is_inner::Bool, t_iv::Iv, c_iv::Vector{Iv}, polys::Vector{Vector{Int}},
                         a_half_lo::Vector{BigFloat}, a_half_hi::Vector{BigFloat},
                         a2k_lo::Vector{BigFloat}, a2k_hi::Vector{BigFloat},
                         ka_half_lo::Vector{BigFloat}, ka_half_hi::Vector{BigFloat},
                         p_re::Vector{Iv}, p_im::Vector{Iv}, b_iv::Vector{Iv}, sc::PolarScratch)
    zj = jet3_exp_ith(th)
    onej = jet3_const(IV_ONE)
    z1j = jet3_sub(onej, zj)
    wj = jet3_mul(zj, z1j)
    half_th = iv_div(th, IV_TWO)
    two_s = iv_mul(IV_TWO, iv_sin(half_th))
    if is_inner
        uj = z1j; Gv = IV_ZERO; G1 = IV_ZERO; G2 = IV_ZERO
        rho = Iv(max(BigFloat(0), two_s.lo), max(BigFloat(0), two_s.hi))
        phi = iv_div(iv_sub(th, PI_IV), IV_TWO)
    else
        uj = jet3_inv(z1j)
        lv, ld1, ld2, _ = jet3_log_abs(z1j)
        fac = iv_sub(IV_ONE, iv_div(t_iv, IV_TWO))
        Gv = iv_mul(fac, lv); G1 = iv_mul(fac, ld1); G2 = iv_mul(fac, ld2)
        rho = iv_div(IV_ONE, two_s)
        phi = iv_div(iv_sub(PI_IV, th), IV_TWO)
    end
    for j in eachindex(polys)
        lv, ld1, ld2, _ = jet3_log_abs(eval_poly_jet3(polys[j], wj))
        Gv = iv_sub(Gv, iv_mul(c_iv[j], lv))
        G1 = iv_sub(G1, iv_mul(c_iv[j], ld1))
        G2 = iv_sub(G2, iv_mul(c_iv[j], ld2))
    end

    K = length(a2k_lo)
    if K > 0
        mpfr_set_si!(sc.acc1l, Clong(0), RNDD); mpfr_set_si!(sc.acc1h, Clong(0), RNDU)
        mpfr_set_si!(sc.acc2l, Clong(0), RNDD); mpfr_set_si!(sc.acc2h, Clong(0), RNDU)
        mpfr_set_si!(sc.acc3l, Clong(0), RNDD); mpfr_set_si!(sc.acc3h, Clong(0), RNDU)
        # rkl = rho^k, rdl = rho^{k-1}, rpl = rho^{k-2} (for inner) or rho^{k+1}/rho^{k+2} (for outer)
        mpfr_set_si!(sc.rkl, Clong(1), RNDD); mpfr_set_si!(sc.rkh, Clong(1), RNDU)
        mpfr_set_si!(sc.rdl, Clong(1), RNDD); mpfr_set_si!(sc.rdh, Clong(1), RNDU)
        @inbounds for k in 1:K
            ck = Clong(k)
            # Shift powers: rpl <- rho^{k-2}, rdl <- rho^{k-1}, rkl <- rho^k
            mpfr_set!(sc.rpl, sc.rdl, RNDD); mpfr_set!(sc.rph, sc.rdh, RNDU)
            mpfr_set!(sc.rdl, sc.rkl, RNDD); mpfr_set!(sc.rdh, sc.rkh, RNDU)
            mpfr_mul!(sc.rkl, sc.rkl, rho.lo, RNDD); mpfr_mul!(sc.rkh, sc.rkh, rho.hi, RNDU)

            # cos(k*th), sin(k*th)
            mpfr_mul_si!(sc.argl, th.lo, ck, RNDD); mpfr_mul_si!(sc.argh, th.hi, ck, RNDU)
            cos_lip!(sc.c1l, sc.c1h, sc.argl, sc.argh, sc.wu)
            sin_lip!(sc.s1l, sc.s1h, sc.argl, sc.argh, sc.wu)

            # S_cos'' += -(k*a_k/2) * cos(k*th)
            mul_ip!(sc.t1l, sc.t1h, ka_half_lo[k], ka_half_hi[k], sc.c1l, sc.c1h, sc)
            mpfr_sub!(sc.acc3l, sc.acc3l, sc.t1h, RNDD); mpfr_sub!(sc.acc3h, sc.acc3h, sc.t1l, RNDU)

            # k*phi -> cos(k*phi)
            mpfr_mul_si!(sc.argl, phi.lo, ck, RNDD); mpfr_mul_si!(sc.argh, phi.hi, ck, RNDU)
            cos_lip!(sc.c2l, sc.c2h, sc.argl, sc.argh, sc.wu)

            # G_trig += (a_k/2k) * (cos(k*th) + rho^k * cos(k*phi))
            mul_pos_ip!(sc.t1l, sc.t1h, sc.rkl, sc.rkh, sc.c2l, sc.c2h)
            mpfr_add!(sc.t1l, sc.t1l, sc.c1l, RNDD); mpfr_add!(sc.t1h, sc.t1h, sc.c1h, RNDU)
            mul_ip!(sc.t2l, sc.t2h, a2k_lo[k], a2k_hi[k], sc.t1l, sc.t1h, sc)
            mpfr_add!(sc.acc1l, sc.acc1l, sc.t2l, RNDD); mpfr_add!(sc.acc1h, sc.acc1h, sc.t2h, RNDU)

            # k*phi + th/2 -> cos & sin
            mpfr_add!(sc.argl, sc.argl, half_th.lo, RNDD); mpfr_add!(sc.argh, sc.argh, half_th.hi, RNDU)
            cos_lip!(sc.c2l, sc.c2h, sc.argl, sc.argh, sc.wu)
            sin_lip!(sc.s2l, sc.s2h, sc.argl, sc.argh, sc.wu)

            # k*phi + th -> cos
            mpfr_add!(sc.argl, sc.argl, half_th.lo, RNDD); mpfr_add!(sc.argh, sc.argh, half_th.hi, RNDU)
            cos_lip!(sc.c3l, sc.c3h, sc.argl, sc.argh, sc.wu)

            if is_inner
                # G1_trig += (a_k/2) * (rho^{k-1}*cos(k*phi+th/2) - sin(k*th))
                mul_pos_ip!(sc.t1l, sc.t1h, sc.rdl, sc.rdh, sc.c2l, sc.c2h)
                mpfr_sub!(sc.t1l, sc.t1l, sc.s1h, RNDD); mpfr_sub!(sc.t1h, sc.t1h, sc.s1l, RNDU)
                mul_ip!(sc.t2l, sc.t2h, a_half_lo[k], a_half_hi[k], sc.t1l, sc.t1h, sc)
                mpfr_add!(sc.acc2l, sc.acc2l, sc.t2l, RNDD); mpfr_add!(sc.acc2h, sc.acc2h, sc.t2h, RNDU)

                # S_u'' += (a_k/2) * ((k-1)*rho^{k-2}*cos(k*phi+th) - rho^{k-1}*sin(k*phi+th/2))
                mul_pos_ip!(sc.t1l, sc.t1h, sc.rdl, sc.rdh, sc.s2l, sc.s2h)
                # -t1 into t3
                mpfr_sub!(sc.t3l, BF_ZERO, sc.t1h, RNDD); mpfr_sub!(sc.t3h, BF_ZERO, sc.t1l, RNDU)
                if k >= 2
                    mpfr_mul_si!(sc.t1l, sc.rpl, Clong(k - 1), RNDD)
                    mpfr_mul_si!(sc.t1h, sc.rph, Clong(k - 1), RNDU)
                    mul_pos_ip!(sc.t2l, sc.t2h, sc.t1l, sc.t1h, sc.c3l, sc.c3h)
                    mpfr_add!(sc.t3l, sc.t3l, sc.t2l, RNDD); mpfr_add!(sc.t3h, sc.t3h, sc.t2h, RNDU)
                end
                mul_ip!(sc.t2l, sc.t2h, a_half_lo[k], a_half_hi[k], sc.t3l, sc.t3h, sc)
                mpfr_add!(sc.acc3l, sc.acc3l, sc.t2l, RNDD); mpfr_add!(sc.acc3h, sc.acc3h, sc.t2h, RNDU)
            else
                # Outer: rp = rho^{k+1}, rp2 = rho^{k+2}
                mpfr_mul!(sc.rpl, sc.rkl, rho.lo, RNDD); mpfr_mul!(sc.rph, sc.rkh, rho.hi, RNDU)
                mpfr_mul!(sc.rp2l, sc.rpl, rho.lo, RNDD); mpfr_mul!(sc.rp2h, sc.rph, rho.hi, RNDU)

                # G1_trig += (a_k/2) * (-rho^{k+1}*cos(k*phi+th/2) - sin(k*th))
                mul_pos_ip!(sc.t1l, sc.t1h, sc.rpl, sc.rph, sc.c2l, sc.c2h)
                mpfr_add!(sc.t2l, sc.t1l, sc.s1l, RNDD); mpfr_add!(sc.t2h, sc.t1h, sc.s1h, RNDU)
                mpfr_sub!(sc.t1l, BF_ZERO, sc.t2h, RNDD); mpfr_sub!(sc.t1h, BF_ZERO, sc.t2l, RNDU)
                mul_ip!(sc.t2l, sc.t2h, a_half_lo[k], a_half_hi[k], sc.t1l, sc.t1h, sc)
                mpfr_add!(sc.acc2l, sc.acc2l, sc.t2l, RNDD); mpfr_add!(sc.acc2h, sc.acc2h, sc.t2h, RNDU)

                # S_u'' += (a_k/2) * (rho^{k+1}*sin(k*phi+th/2) + (k+1)*rho^{k+2}*cos(k*phi+th))
                mul_pos_ip!(sc.t3l, sc.t3h, sc.rpl, sc.rph, sc.s2l, sc.s2h)
                mpfr_mul_si!(sc.t1l, sc.rp2l, Clong(k + 1), RNDD)
                mpfr_mul_si!(sc.t1h, sc.rp2h, Clong(k + 1), RNDU)
                mul_pos_ip!(sc.t2l, sc.t2h, sc.t1l, sc.t1h, sc.c3l, sc.c3h)
                mpfr_add!(sc.t3l, sc.t3l, sc.t2l, RNDD); mpfr_add!(sc.t3h, sc.t3h, sc.t2h, RNDU)
                mul_ip!(sc.t2l, sc.t2h, a_half_lo[k], a_half_hi[k], sc.t3l, sc.t3h, sc)
                mpfr_add!(sc.acc3l, sc.acc3l, sc.t2l, RNDD); mpfr_add!(sc.acc3h, sc.acc3h, sc.t2h, RNDU)
            end
        end
        Gv = iv_add(Gv, Iv(copy(sc.acc1l), copy(sc.acc1h)))
        G1 = iv_add(G1, Iv(copy(sc.acc2l), copy(sc.acc2h)))
        G2 = iv_add(G2, Iv(copy(sc.acc3l), copy(sc.acc3h)))
    end

    for m in eachindex(b_iv)
        bm = b_iv[m]
        pj = jet3_const(p_re[m], p_im[m]); pcj = jet3_const(p_re[m], iv_neg(p_im[m]))
        for argj in (zj, uj)
            v1, d11, d21, _ = jet3_log_abs(jet3_sub(onej, jet3_mul(pj, argj)))
            v2, d12, d22, _ = jet3_log_abs(jet3_sub(onej, jet3_mul(pcj, argj)))
            Gv = iv_sub(Gv, iv_mul(bm, iv_div(iv_add(v1, v2), IV_TWO)))
            G1 = iv_sub(G1, iv_mul(bm, iv_div(iv_add(d11, d12), IV_TWO)))
            G2 = iv_sub(G2, iv_mul(bm, iv_div(iv_add(d21, d22), IV_TWO)))
        end
    end
    return Gv, G1, G2
end

function bound_G_d3_iv(th_iv::Iv, is_inner::Bool, t_iv::Iv, c_iv::Vector{Iv}, polys::Vector{Vector{Int}},
                       M3_trig_ub::Iv, p_re::Vector{Iv}, p_im::Vector{Iv}, b_iv::Vector{Iv})
    zj = jet3_exp_ith(th_iv)
    onej = jet3_const(IV_ONE)
    z1j = jet3_sub(onej, zj)
    wj = jet3_mul(zj, z1j)
    if is_inner
        uj = z1j; d3 = IV_ZERO
    else
        uj = jet3_inv(z1j)
        _, _, _, ld3 = jet3_log_abs(z1j)
        d3 = iv_mul(iv_sub(IV_ONE, iv_div(t_iv, IV_TWO)), ld3)
    end
    for j in eachindex(polys)
        _, _, _, ld3 = jet3_log_abs(eval_poly_jet3(polys[j], wj))
        d3 = iv_sub(d3, iv_mul(c_iv[j], ld3))
    end
    for m in eachindex(b_iv)
        bm = b_iv[m]
        pj = jet3_const(p_re[m], p_im[m]); pcj = jet3_const(p_re[m], iv_neg(p_im[m]))
        for argj in (zj, uj)
            _, _, _, d31 = jet3_log_abs(jet3_sub(onej, jet3_mul(pj, argj)))
            _, _, _, d32 = jet3_log_abs(jet3_sub(onej, jet3_mul(pcj, argj)))
            d3 = iv_sub(d3, iv_mul(bm, iv_div(iv_add(d31, d32), IV_TWO)))
        end
    end
    return iv_hi_pt(iv_add(iv_abs_ub(d3), M3_trig_ub))
end

function certify_cap(a_pt::Iv, b_pt::Iv, root_idx::Int, br_mode::Symbol,
                     t_iv::Iv, c_iv::Vector{Iv}, polys::Vector{Vector{Int}},
                     a2k_lo::Vector{BigFloat}, a2k_hi::Vector{BigFloat}, M1_trig_ub::Iv,
                     p_re::Vector{Iv}, p_im::Vector{Iv}, b_iv::Vector{Iv}, req_G::Iv, sc::PolarScratch)
    th_iv = Iv(a_pt.lo, b_pt.hi)
    mid = iv_div(iv_add(a_pt, b_pt), IV_TWO)
    h_ub = iv_hi_pt(iv_div(iv_sub(b_pt, a_pt), IV_TWO))

    two_sm = iv_mul(IV_TWO, iv_sin(iv_div(mid, IV_TWO)))
    if br_mode == :inner || two_sm.hi <= 1
        rho_m = Iv(max(BigFloat(0), two_sm.lo), max(BigFloat(0), two_sm.hi))
        phi_m = iv_div(iv_sub(mid, PI_IV), IV_TWO)
    else
        rho_m = iv_div(IV_ONE, two_sm)
        phi_m = iv_div(iv_sub(PI_IV, mid), IV_TWO)
    end
    trig_mid = IV_ZERO
    K = length(a2k_lo)
    if K > 0
        mpfr_set_si!(sc.acc1l, Clong(0), RNDD); mpfr_set_si!(sc.acc1h, Clong(0), RNDU)
        mpfr_set_si!(sc.rkl, Clong(1), RNDD); mpfr_set_si!(sc.rkh, Clong(1), RNDU)
        for k in 1:K
            ck = Clong(k)
            mpfr_mul!(sc.rkl, sc.rkl, rho_m.lo, RNDD); mpfr_mul!(sc.rkh, sc.rkh, rho_m.hi, RNDU)
            mpfr_mul_si!(sc.argl, mid.lo, ck, RNDD); mpfr_mul_si!(sc.argh, mid.hi, ck, RNDU)
            cos_lip!(sc.c1l, sc.c1h, sc.argl, sc.argh, sc.wu)
            mpfr_mul_si!(sc.argl, phi_m.lo, ck, RNDD); mpfr_mul_si!(sc.argh, phi_m.hi, ck, RNDU)
            cos_lip!(sc.c2l, sc.c2h, sc.argl, sc.argh, sc.wu)
            mul_pos_ip!(sc.t1l, sc.t1h, sc.rkl, sc.rkh, sc.c2l, sc.c2h)
            mpfr_add!(sc.t1l, sc.t1l, sc.c1l, RNDD); mpfr_add!(sc.t1h, sc.t1h, sc.c1h, RNDU)
            mul_ip!(sc.t2l, sc.t2h, a2k_lo[k], a2k_hi[k], sc.t1l, sc.t1h, sc)
            mpfr_add!(sc.acc1l, sc.acc1l, sc.t2l, RNDD); mpfr_add!(sc.acc1h, sc.acc1h, sc.t2h, RNDU)
        end
        trig_mid = Iv(copy(sc.acc1l), copy(sc.acc1h))
    end
    G_lb = iv_lo_pt(iv_sub(trig_mid, iv_mul(M1_trig_ub, h_ub)))
    fac_outer = iv_sub(IV_ONE, iv_div(t_iv, IV_TWO))
    fac_outer.lo > 0 || error("t >= 2")
    if br_mode == :outer
        two_s_i = iv_mul(IV_TWO, iv_sin(iv_div(th_iv, IV_TWO)))
        two_s_i.lo > 1 || error("Outer cap must satisfy 2*sin(th/2) > 1")
        G_lb = iv_lo_pt(iv_add(G_lb, iv_mul(fac_outer, iv_log(two_s_i))))
    end

    ci = iv_cos(th_iv); si = iv_sin(th_iv)
    z1i_r = iv_sub(IV_ONE, ci); z1i_i = iv_neg(si)
    wr, wi = c_mul(ci, si, z1i_r, z1i_i)
    for j in eachindex(polys)
        wc = polys[j]
        qr = iv_int(wc[end]); qi = IV_ZERO
        for idx in (length(wc) - 1):-1:1
            nr, ni = c_mul(qr, qi, wr, wi)
            qr = iv_add(nr, iv_int(wc[idx])); qi = ni
        end
        r2_q = iv_add(iv_sq(qr), iv_sq(qi))
        r2_q.hi > 0 || error("Zero upper bound in cap")
        G_lb = iv_lo_pt(iv_sub(G_lb, iv_div(iv_mul(c_iv[j], iv_log(iv_hi_pt(r2_q))), IV_TWO)))
    end

    r1sq_i = iv_add(iv_sq(z1i_r), iv_sq(z1i_i))
    if br_mode == :inner
        ui_r = z1i_r; ui_i = z1i_i
    elseif br_mode == :outer
        ui_r = iv_div(z1i_r, r1sq_i); ui_i = iv_div(iv_neg(z1i_i), r1sq_i)
    else
        inv_r = iv_div(z1i_r, r1sq_i); inv_i = iv_div(iv_neg(z1i_i), r1sq_i)
        ui_r = iv_span(z1i_r, inv_r); ui_i = iv_span(z1i_i, inv_i)
    end
    for m in eachindex(b_iv)
        bm = b_iv[m]; xr = p_re[m]; yi = p_im[m]
        for (ar, ai) in ((ci, si), (ui_r, ui_i))
            a1r = iv_add(iv_sub(IV_ONE, iv_mul(xr, ar)), iv_mul(yi, ai))
            a1i = iv_neg(iv_add(iv_mul(xr, ai), iv_mul(yi, ar)))
            a2r = iv_sub(iv_sub(IV_ONE, iv_mul(xr, ar)), iv_mul(yi, ai))
            a2i = iv_neg(iv_sub(iv_mul(xr, ai), iv_mul(yi, ar)))
            d1 = iv_add(iv_sq(a1r), iv_sq(a1i)); d2 = iv_add(iv_sq(a2r), iv_sq(a2i))
            (d1.lo > 0 && d2.lo > 0) || error("Pole denom hit 0 in cap")
            upm = iv_div(iv_add(iv_log(d1), iv_log(d2)), iv_int(4))
            G_lb = iv_lo_pt(iv_sub(G_lb, iv_mul(bm, upm)))
        end
    end
    G_lb.lo > req_G.hi || error("Cap failed around poly $root_idx: $(Float64(G_lb.lo)) <= $(Float64(req_G.hi))")
    return G_lb
end

function verify_cert(cert::Dict{String, Any}, target_rat::Rational{BigInt}; verbose::Bool=true, precomp=nothing)
    t0 = time()
    t_rat = parse_rat(cert["t_mass"])
    t_rat > 0 || return (false, "t_mass <= 0", Dict{String,Any}(), nothing)

    polys = Vector{Vector{Int}}(); degs = Int[]
    for p in cert["polynomials_in_w_z_1_minus_z"]
        wc = Int[Int(x) for x in p["coeffs_low_to_high"]]
        (length(wc) >= 2 && wc[end] != 0) || return (false, "Invalid poly", Dict{String,Any}(), nothing)
        reduce(gcd, abs.(wc)) == 1 || return (false, "Non-primitive poly", Dict{String,Any}(), nothing)
        dz = 2 * (length(wc) - 1)
        dz == Int(p["deg_z"]) || return (false, "deg_z mismatch", Dict{String,Any}(), nothing)
        push!(polys, wc); push!(degs, dz)
    end
    c_rats = [parse_rat(s) for s in cert["c_weights"]]
    (length(c_rats) == length(polys) && all(x -> x >= 0, c_rats)) || return (false, "Invalid c_weights", Dict{String,Any}(), nothing)

    B_rat = (t_rat + sum(c_rats[j] * degs[j] for j in eachindex(polys))) // 2
    B_rat < 1 || return (false, "Budget B >= 1: $(Float64(B_rat))", Dict{String,Any}(), nothing)

    p_re_r = Rational{BigInt}[]; p_im_r = Rational{BigInt}[]
    for pole in cert["poisson_poles_xy"]
        xr = parse_rat(pole["re"]); yr = parse_rat(pole["im"])
        (xr * xr + yr * yr < 1) || return (false, "Pole not strictly inside unit disk", Dict{String,Any}(), nothing)
        push!(p_re_r, xr); push!(p_im_r, yr)
    end
    b_rats = [parse_rat(s) for s in cert["b_pole_weights"]]
    a_rats = [parse_rat(s) for s in cert["a_cos_weights"]]
    length(b_rats) == length(p_re_r) || return (false, "b length mismatch", Dict{String,Any}(), nothing)

    K = length(a_rats)
    t_iv = iv_rat(t_rat)
    c_iv = [iv_rat(x) for x in c_rats]
    a_iv = [iv_rat(x) for x in a_rats]
    a_lo = [x.lo for x in a_iv]; a_hi = [x.hi for x in a_iv]
    a_half_iv = [iv_rat(a_rats[k] // 2) for k in 1:K]
    a_half_lo = [x.lo for x in a_half_iv]; a_half_hi = [x.hi for x in a_half_iv]
    a2k_iv = [iv_rat(a_rats[k] // (2 * k)) for k in 1:K]
    a2k_lo = [x.lo for x in a2k_iv]; a2k_hi = [x.hi for x in a2k_iv]
    ka_half_iv = [iv_rat((k * a_rats[k]) // 2) for k in 1:K]
    ka_half_lo = [x.lo for x in ka_half_iv]; ka_half_hi = [x.hi for x in ka_half_iv]
    b_iv = [iv_rat(x) for x in b_rats]
    p_re = [iv_rat(x) for x in p_re_r]; p_im = [iv_rat(x) for x in p_im_r]
    p_r2 = [iv_rat(p_re_r[m]^2 + p_im_r[m]^2) for m in eachindex(b_rats)]
    p_r  = [iv_sqrt(x) for x in p_r2]

    if verbose
        @printf("  [1/4] Exact GMP Rational hypotheses PASS: B = %.15f < 1, %d primitive polys, %d poles in D, K=%d\n",
                Float64(B_rat), length(polys), length(b_rats), K)
        flush(stdout)
    end

    t_q0 = time()
    if precomp !== nothing
        I00, I01_iv, en_iv, n_qpan, n_qev, q_err = precomp
    else
        I00 = IV_ZERO
        for k in 1:K
            I00 = iv_sub(I00, iv_div(iv_sq(a_iv[k]), iv_int(4 * k)))
        end
        sc_i00 = PolarScratch()
        for m in eachindex(b_iv)
            xr = p_re_r[m]; yr = p_im_r[m]
            th0 = if xr > 0; iv_atan(iv_rat(yr // xr))
            elseif xr < 0 && yr >= 0; iv_add(PI_IV, iv_atan(iv_rat(yr // xr)))
            elseif xr < 0 && yr < 0; iv_sub(iv_atan(iv_rat(yr // xr)), PI_IV)
            else; yr >= 0 ? PI_HALF_IV : iv_neg(PI_HALF_IV); end
            s_c = IV_ZERO; rk = IV_ONE
            for k in 1:K
                rk = Iv(bf_mul(rk.lo, p_r[m].lo, RNDD), bf_mul(rk.hi, p_r[m].hi, RNDU))
                mpfr_mul_si!(sc_i00.argl, th0.lo, Clong(k), RNDD)
                mpfr_mul_si!(sc_i00.argh, th0.hi, Clong(k), RNDU)
                cos_lip!(sc_i00.c1l, sc_i00.c1h, sc_i00.argl, sc_i00.argh, sc_i00.wu)
                ck_iv = Iv(copy(sc_i00.c1l), copy(sc_i00.c1h))
                s_c = iv_add(s_c, iv_mul(iv_div(a_iv[k], iv_int(k)), iv_mul(rk, ck_iv)))
            end
            I00 = iv_sub(I00, iv_mul(b_iv[m], s_c))
        end
        for m1 in eachindex(b_iv), m2 in eachindex(b_iv)
            x1 = p_re_r[m1]; y1 = p_im_r[m1]; x2 = p_re_r[m2]; y2 = p_im_r[m2]
            a1r = 1 - x1 * x2 + y1 * y2; a1i = -(x1 * y2 + y1 * x2)
            a2r = 1 - x1 * x2 - y1 * y2; a2i = -(-x1 * y2 + y1 * x2)
            I00 = iv_add(I00, iv_mul(iv_rat((b_rats[m1] * b_rats[m2]) // 4),
                                     iv_add(iv_log(iv_rat(a1r^2 + a1i^2)), iv_log(iv_rat(a2r^2 + a2i^2)))))
        end
        I01_iv, n_qpan, n_qev, q_err = certify_I01(t_iv, a_iv, a_lo, a_hi, a2k_lo, a2k_hi, p_re, p_im, p_r, p_r2, b_iv)
        en_iv = iv_div(iv_mul(IV_TWO, iv_add(I00, I01_iv)), iv_mul(IV_TWO, t_iv))
    end
    t_q1 = time()
    if verbose
        @printf("  [2/4] Energy certified (%.2fs, %d CC panels, %d pts, err <= %.3e):\n", t_q1 - t_q0, n_qpan, n_qev, q_err)
        println("        I00    in [", @sprintf("%.18e", I00.lo), ", ", @sprintf("%.18e", I00.hi), "]")
        println("        I01    in [", @sprintf("%.18e", I01_iv.lo), ", ", @sprintf("%.18e", I01_iv.hi), "]")
        println("        I/(2t) in [", @sprintf("%.16e", en_iv.lo), ", ", @sprintf("%.16e", en_iv.hi), "]")
        flush(stdout)
    end

    target_iv = iv_rat(target_rat)
    req_G = iv_hi_pt(iv_sub(target_iv, en_iv))

    M1_cos = IV_ZERO; M3_cos = IV_ZERO; M3_out_extra = IV_ZERO
    for k in 1:K
        au = iv_abs_ub(a_iv[k])
        M1_cos = iv_hi_pt(iv_add(M1_cos, iv_div(au, IV_TWO)))
        M3_cos = iv_hi_pt(iv_add(M3_cos, iv_div(iv_mul(iv_int(k * k), au), IV_TWO)))
        M3_out_extra = iv_hi_pt(iv_add(M3_out_extra, iv_div(iv_mul(iv_int(6 * k + 6), au), IV_TWO)))
    end
    M1_trig_ub = iv_hi_pt(iv_mul(IV_TWO, M1_cos))
    M3_trig_in = iv_hi_pt(iv_mul(IV_TWO, M3_cos))
    M3_trig_out = iv_hi_pt(iv_add(M3_trig_in, M3_out_extra))

    t_g0 = time()
    sc0 = PolarScratch()
    q_0_hi = Rational{BigInt}(1, 100000)
    q_pi3_lo = Rational{BigInt}(1047190, 1000000)
    q_pi3_hi = Rational{BigInt}(1047205, 1000000)
    @assert iv_rat(q_pi3_lo).hi < PI3_IV.lo && PI3_IV.hi < iv_rat(q_pi3_hi).lo

    caps = Tuple{String, Float64}[]
    lb_c0 = certify_cap(IV_ZERO, iv_rat(q_0_hi), 1, :inner, t_iv, c_iv, polys, a2k_lo, a2k_hi, M1_trig_ub, p_re, p_im, b_iv, req_G, sc0)
    push!(caps, ("theta=0 (Q1)", Float64(lb_c0.lo)))
    lb_cp3 = certify_cap(iv_rat(q_pi3_lo), iv_rat(q_pi3_hi), 2, :straddle, t_iv, c_iv, polys, a2k_lo, a2k_hi, M1_trig_ub, p_re, p_im, b_iv, req_G, sc0)
    push!(caps, ("theta=pi/3 (Q2)", Float64(lb_cp3.lo)))
    min_G_cap = (lb_c0.lo <= lb_cp3.lo) ? lb_c0 : lb_cp3

    if length(polys) >= 3
        q_p5_lo = Rational{BigInt}(62831852, 100000000); q_p5_hi = Rational{BigInt}(62831854, 100000000)
        pi5 = iv_div(PI_IV, iv_int(5))
        @assert iv_rat(q_p5_lo).hi < pi5.lo && pi5.hi < iv_rat(q_p5_hi).lo
        lb_cp5 = certify_cap(iv_rat(q_p5_lo), iv_rat(q_p5_hi), 3, :inner, t_iv, c_iv, polys, a2k_lo, a2k_hi, M1_trig_ub, p_re, p_im, b_iv, req_G, sc0)
        push!(caps, ("theta=pi/5 (Q3)", Float64(lb_cp5.lo)))
        if lb_cp5.lo < min_G_cap.lo; min_G_cap = lb_cp5; end

        q_3p5_lo = Rational{BigInt}(188495558, 100000000); q_3p5_hi = Rational{BigInt}(188495561, 100000000)
        pi35 = iv_div(iv_mul(IV_THREE, PI_IV), iv_int(5))
        @assert iv_rat(q_3p5_lo).hi < pi35.lo && pi35.hi < iv_rat(q_3p5_hi).lo
        lb_c3p5 = certify_cap(iv_rat(q_3p5_lo), iv_rat(q_3p5_hi), 3, :outer, t_iv, c_iv, polys, a2k_lo, a2k_hi, M1_trig_ub, p_re, p_im, b_iv, req_G, sc0)
        push!(caps, ("theta=3pi/5 (Q3)", Float64(lb_c3p5.lo)))
        if lb_c3p5.lo < min_G_cap.lo; min_G_cap = lb_c3p5; end

        arcs = [
            (true, iv_rat(q_0_hi), iv_rat(q_p5_lo)),
            (true, iv_rat(q_p5_hi), iv_rat(q_pi3_lo)),
            (false, iv_rat(q_pi3_hi), iv_rat(q_3p5_lo)),
            (false, iv_rat(q_3p5_hi), PI_IV),
        ]
    else
        arcs = [
            (true, iv_rat(q_0_hi), iv_rat(q_pi3_lo)),
            (false, iv_rat(q_pi3_hi), PI_IV),
        ]
    end

    # Seed fine initial chunks across all arcs and run parallel Taylor-3 bisection across JULIA_NUM_THREADS=2!
    chunks = Tuple{Bool, Iv, Iv}[]
    for (is_inner, arc_lo, arc_hi) in arcs
        n_init = max(8, ceil(Int, Float64(iv_sub(arc_hi, arc_lo).hi) / 0.015))
        span = iv_sub(arc_hi, arc_lo)
        for i in 0:(n_init - 1)
            ai = iv_add(arc_lo, iv_div(iv_mul(span, iv_int(i)), iv_int(n_init)))
            bi = iv_add(arc_lo, iv_div(iv_mul(span, iv_int(i + 1)), iv_int(n_init)))
            push!(chunks, (is_inner, ai, bi))
        end
    end

    nch = length(chunks)
    ch_ok = fill(true, nch)
    ch_msg = fill("", nch)
    ch_minG = fill(min_G_cap, nch)
    ch_panels = zeros(Int, nch)
    ch_depth = zeros(Int, nch)
    aborted = Threads.Atomic{Bool}(false)
    scratches = [PolarScratch() for _ in 1:Threads.maxthreadid()]
    half_iv = iv_div(IV_ONE, IV_TWO)
    sixth_iv = iv_div(IV_ONE, IV_SIX)

    Threads.@threads for ci in 1:nch
        aborted[] && continue
        setprecision(BigFloat, PREC_BITS)
        sc = scratches[Threads.threadid()]
        is_inner, c_lo, c_hi = chunks[ci]
        M3_tr = is_inner ? M3_trig_in : M3_trig_out
        stack = Tuple{Iv, Iv, Int}[(c_lo, c_hi, 0)]
        local_min = min_G_cap
        local_pan = 0
        local_md = 0

        while !isempty(stack)
            if aborted[]; break; end
            a_pt, b_pt, depth = pop!(stack)
            if depth > local_md; local_md = depth; end
            mid = iv_mul(iv_add(a_pt, b_pt), half_iv)
            h_ub = iv_hi_pt(iv_mul(iv_sub(b_pt, a_pt), half_iv))
            th_iv = Iv(a_pt.lo, b_pt.hi)

            Gm, G1m, G2m = eval_G_G1_G2_pt(mid, is_inner, t_iv, c_iv, polys,
                                           a_half_lo, a_half_hi, a2k_lo, a2k_hi, ka_half_lo, ka_half_hi,
                                           p_re, p_im, b_iv, sc)
            if Gm.hi < req_G.lo
                ch_ok[ci] = false
                ch_msg[ci] = @sprintf("Counterexample at th=%.12f: G <= %.15f < req=%.15f", Float64(mid.lo), Float64(Gm.hi), Float64(req_G.lo))
                aborted[] = true
                break
            end

            M3 = try
                bound_G_d3_iv(th_iv, is_inner, t_iv, c_iv, polys, M3_tr, p_re, p_im, b_iv)
            catch
                nothing
            end

            passed_lb = nothing
            if M3 !== nothing
                h2 = iv_sq(h_ub)
                h3 = iv_mul(h2, h_ub)
                rem3 = iv_hi_pt(iv_mul(sixth_iv, iv_mul(M3, h3)))
                g1_ub = iv_abs_ub(G1m)
                c2_lo = iv_lo_pt(G2m)
                # Exact quadratic lower bound on q(u) = -g1_ub * u + 0.5 * c2_lo * u^2 for u in [0, h_ub]
                q_end = iv_lo_pt(iv_add(iv_neg(iv_mul(g1_ub, h_ub)), iv_mul(half_iv, iv_mul(c2_lo, h2))))
                if c2_lo.lo > 0
                    # Global minimum of convex quadratic is -g1^2 / (2 c2); tighter endpoint if g1 >= c2 * h
                    if g1_ub.lo >= iv_mul(c2_lo, h_ub).hi
                        q_min = q_end
                    else
                        q_min = iv_lo_pt(iv_neg(iv_div(iv_sq(g1_ub), iv_mul(IV_TWO, c2_lo))))
                    end
                else
                    q_min = q_end
                end
                lb_t3 = iv_lo_pt(iv_sub(iv_add(Gm, q_min), rem3))
                if lb_t3.lo > req_G.hi
                    passed_lb = lb_t3
                else
                    # Strict monotonicity via Taylor-2 on G': |G'(m+s) - G'(m)| <= |G''(m)|*h + 0.5*M3*h^2
                    dg1_ub = iv_hi_pt(iv_add(iv_mul(iv_abs_ub(G2m), h_ub), iv_mul(half_iv, iv_mul(M3, h2))))
                    if G1m.lo > dg1_ub.hi
                        Ga, _, _ = eval_G_G1_G2_pt(a_pt, is_inner, t_iv, c_iv, polys,
                                                   a_half_lo, a_half_hi, a2k_lo, a2k_hi, ka_half_lo, ka_half_hi,
                                                   p_re, p_im, b_iv, sc)
                        if Ga.hi < req_G.lo
                            ch_ok[ci] = false
                            ch_msg[ci] = @sprintf("Counterexample at left endpoint th=%.12f: G <= %.15f", Float64(a_pt.lo), Float64(Ga.hi))
                            aborted[] = true; break
                        end
                        if Ga.lo > req_G.hi; passed_lb = iv_lo_pt(Ga); end
                    elseif G1m.hi < -dg1_ub.hi
                        Gb, _, _ = eval_G_G1_G2_pt(b_pt, is_inner, t_iv, c_iv, polys,
                                                   a_half_lo, a_half_hi, a2k_lo, a2k_hi, ka_half_lo, ka_half_hi,
                                                   p_re, p_im, b_iv, sc)
                        if Gb.hi < req_G.lo
                            ch_ok[ci] = false
                            ch_msg[ci] = @sprintf("Counterexample at right endpoint th=%.12f: G <= %.15f", Float64(b_pt.lo), Float64(Gb.hi))
                            aborted[] = true; break
                        end
                        if Gb.lo > req_G.hi; passed_lb = iv_lo_pt(Gb); end
                    end
                end
            end

            if passed_lb !== nothing
                local_pan += 1
                if passed_lb.lo < local_min.lo; local_min = passed_lb; end
            else
                if depth >= 36
                    ch_ok[ci] = false; ch_msg[ci] = "Max bisection depth reached"; aborted[] = true; break
                end
                push!(stack, (mid, b_pt, depth + 1))
                push!(stack, (a_pt, mid, depth + 1))
            end
        end
        ch_minG[ci] = local_min; ch_panels[ci] = local_pan; ch_depth[ci] = local_md
    end

    for ci in 1:nch
        if !ch_ok[ci]
            return (false, ch_msg[ci], Dict{String,Any}(), (I00, I01_iv, en_iv, n_qpan, n_qev, q_err))
        end
    end
    min_G_cert = min_G_cap
    for ci in 1:nch
        if ch_minG[ci].lo < min_G_cert.lo; min_G_cert = ch_minG[ci]; end
    end
    total_G_panels = sum(ch_panels)
    max_depth = maximum(ch_depth)

    t_g1 = time()
    total_lb = iv_lo_pt(iv_add(min_G_cert, en_iv))
    passed = total_lb.lo > target_iv.hi
    if verbose
        @printf("  [3/4] Global min G certified (%.2fs, %d panels + %d caps, max_depth=%d):\n", t_g1 - t_g0, total_G_panels, length(caps), max_depth)
        println("        Caps: ", caps)
        println("        Certified min_G >= ", @sprintf("%.16f", min_G_cert.lo))
        println("  [4/4] FINAL OUTWARD-ROUNDED TOTAL LOWER BOUND:")
        @printf("        C_{82a} >= %.16f > %s/%s = %.12f  [PASS=%s]\n",
                Float64(total_lb.lo), string(numerator(target_rat)), string(denominator(target_rat)), Float64(target_rat), string(passed))
        @printf("        Elapsed: %.2fs\n", time() - t0)
        flush(stdout)
    end

    rec = Dict{String, Any}(
        "engine" => "Julia + native C GMP Rational{BigInt} + native C 96-bit MPFR (MPFRRoundDown/MPFRRoundUp, Taylor-3 + CJet3)",
        "passed" => passed,
        "target_rational" => "$(numerator(target_rat))/$(denominator(target_rat))",
        "B_exact" => "$(numerator(B_rat))/$(denominator(B_rat))",
        "B_float" => Float64(B_rat),
        "I00_interval" => [@sprintf("%.18e", I00.lo), @sprintf("%.18e", I00.hi)],
        "I01_interval" => [@sprintf("%.18e", I01_iv.lo), @sprintf("%.18e", I01_iv.hi)],
        "energy_term_interval" => [@sprintf("%.16e", en_iv.lo), @sprintf("%.16e", en_iv.hi)],
        "I01_cc_panels" => n_qpan,
        "I01_cc_evals" => n_qev,
        "I01_analytic_err_bound" => q_err,
        "G_certified_panels" => total_G_panels,
        "G_max_depth" => max_depth,
        "certified_min_G_lb" => @sprintf("%.18f", min_G_cert.lo),
        "certified_total_lb" => @sprintf("%.18f", total_lb.lo),
        "margin_above_target" => Float64(iv_sub(total_lb, target_iv).lo),
        "elapsed_seconds" => round(time() - t0, digits=3),
    )
    return (passed, passed ? "CERTIFIED_PASS" : "FAILED_BOUND", rec, (I00, I01_iv, en_iv, n_qpan, n_qev, q_err))
end

function to_json(x)
    if x isa Dict
        items = ["\"$k\": " * to_json(v) for (k, v) in sort(collect(x), by=first)]
        return "{\n  " * join(items, ",\n  ") * "\n}"
    elseif x isa Vector
        return "[" * join([to_json(v) for v in x], ", ") * "]"
    elseif x isa String
        return "\"" * replace(x, "\\" => "\\\\", "\"" => "\\\"") * "\""
    elseif x isa Bool
        return x ? "true" : "false"
    else
        return string(x)
    end
end

function main()
    println("========================================================================================")
    println("ENGINE 1 (JULIA + NATIVE C GMP + 96-BIT MPFR TAYLOR-3) — C_{82a} LB VERIFIER")
    println("========================================================================================"); flush(stdout)
    cert_path = "outputs/wave9_20261212/teorth_opt_world_records/certificates/c82a_lb_cert.json"
    cert = parse_json_file(cert_path)
    sha = bytes2hex(sha256(read(cert_path)))
    println("Certificate: ", cert_path, " (SHA-256: ", sha, ")"); flush(stdout)

    println("\n--- BENCHMARK SANITY CHECK (Zagier 2-poly baseline -> C_82a >= 0.2380) ---"); flush(stdout)
    bench = Dict{String, Any}(
        "polynomials_in_w_z_1_minus_z" => cert["polynomials_in_w_z_1_minus_z"][1:2],
        "t_mass" => "1/1000",
        "c_weights" => Any["1/4", "1/4"],
        "poisson_poles_xy" => Any[],
        "b_pole_weights" => Any[],
        "a_cos_weights" => Any[],
    )
    b_ok, b_msg, b_rec, _ = verify_cert(bench, Rational{BigInt}(238, 1000); verbose=true)
    @assert b_ok "Benchmark failed: $b_msg"
    println("  BENCHMARK PASS! (certified >= ", b_rec["certified_total_lb"], ")"); flush(stdout)

    println("\n--- MAIN WORLD RECORD #4 CERTIFICATION: C_{82a} >= 24983253/100000000 = 0.24983253 ---"); flush(stdout)
    target = parse_rat(cert["claimed_certified_bound_rational"])
    ok, msg, rec, precomp = verify_cert(cert, target; verbose=true)
    @assert ok "MAIN CERTIFICATION FAILED: $msg"

    println("\n--- ADVERSARIAL NEGATIVE CONTROLS (4/4 MUST REJECT) ---"); flush(stdout)
    nc1_ok, nc1_msg, _, _ = verify_cert(cert, Rational{BigInt}(24983255, 100000000); verbose=false, precomp=precomp)
    println("  NC1 (overclaimed target 0.24983255): rejected=", !nc1_ok, " | ", nc1_msg); flush(stdout)
    @assert !nc1_ok

    c_nc2 = deepcopy(cert)
    c_nc2["poisson_poles_xy"][1] = Dict{String,Any}("re" => "9/10", "im" => "6/10")
    nc2_ok, nc2_msg, _, _ = verify_cert(c_nc2, target; verbose=false)
    println("  NC2 (pole outside unit disk):       rejected=", !nc2_ok, " | ", nc2_msg); flush(stdout)
    @assert !nc2_ok

    c_nc3 = deepcopy(cert)
    c_nc3["c_weights"][1] = "9/10"
    nc3_ok, nc3_msg, _, _ = verify_cert(c_nc3, target; verbose=false)
    println("  NC3 (budget B >= 1):                rejected=", !nc3_ok, " | ", nc3_msg); flush(stdout)
    @assert !nc3_ok

    c_nc4 = deepcopy(cert)
    a1_bad = parse_rat(cert["a_cos_weights"][1]) + Rational{BigInt}(1, 100)
    c_nc4["a_cos_weights"][1] = "$(numerator(a1_bad))/$(denominator(a1_bad))"
    nc4_ok, nc4_msg, _, _ = verify_cert(c_nc4, target; verbose=false)
    println("  NC4 (corrupted a_1 by +0.01):       rejected=", !nc4_ok, " | ", nc4_msg); flush(stdout)
    @assert !nc4_ok

    rec["certificate_sha256"] = sha
    rec["benchmark_2poly_lb"] = b_rec["certified_total_lb"]
    rec["negative_controls"] = Dict{String, Any}(
        "NC1_overclaim" => Dict("rejected" => true, "reason" => nc1_msg),
        "NC2_pole_outside_D" => Dict("rejected" => true, "reason" => nc2_msg),
        "NC3_budget_ge_1" => Dict("rejected" => true, "reason" => nc3_msg),
        "NC4_corrupted_a1" => Dict("rejected" => true, "reason" => nc4_msg),
    )

    out_path = "outputs/wave9_20261212/teorth_opt_world_records/certificates/c82a_julia_mpfr_receipt.json"
    write(out_path, to_json(rec))
    println("\nALL JULIA NATIVE-MPFR CHECKS PASSED! Saved receipt to ", out_path); flush(stdout)
end

main()
