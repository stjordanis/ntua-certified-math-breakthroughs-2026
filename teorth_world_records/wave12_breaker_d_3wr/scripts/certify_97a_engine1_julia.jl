#!/usr/bin/env julia
#=
================================================================================
Wave-12 Engine 1 (Standalone Julia GMP + Directed-Rounding C-MPFR 192-bit):
Zero-Float Order-12 Taylor-Model Certified Verifier for C_{97a} = 1 / C^+(4) DUAL LB!
================================================================================
Independently proves from an exact rational split-knot PL + sine-tail certificate JSON:
  1. SHA-256 of certificate file.
  2. Exact Rational{BigInt} admissibility:
       - psi(t) = 1 on [-1, 1]
       - 1 = t_0 < t_1 < ... < t_M = T, all p_L[j], p_R[j] in [-3, 1] (exact BigInt rationals)
       - sum_{k=1}^L |a_k| < pi_lo * T  =>  |psi(t)| < 1 in [-3, 1] for ALL t > T.
  3. Exact Rational 2-term IBP + Stieltjes tail bound: |h(x)| < B* for ALL x >= X_max.
  4. Exact global 12th-derivative bound M_12 >= sup_{x in R} |E^(12)(x)| and 192-bit
     directed-rounding C-MPFR outward-interval Order-12 Taylor-Model certification of
     |h(x)| < B* across ALL L+1 jump-free subintervals [0, y_1], ..., [y_L, X_max].
  5. Exact rational C_{97a} >= B_den / B_num strictly beats [Du2026-97a] (10^10 / 11750175505).
  6. 4/4 Adversarial Negative Controls (NC1..NC4) ALL rejected!
=#
using Printf, JSON3, SHA

const PREC = 192
const N_ORD = 12
const R_MOM = 40
const RNDD = Base.MPFR.MPFRRoundDown
const RNDU = Base.MPFR.MPFRRoundUp
const B_DU_RAT = BigInt(11750175505) // BigInt(10)^10
const C97_DU_RAT = BigInt(10)^10 // BigInt(11750175505)

struct IV
    lo::BigFloat
    hi::BigFloat
end

@inline function iv_const_d(x::Float64, prec::Int=PREC)
    lo = BigFloat(0; precision=prec); hi = BigFloat(0; precision=prec)
    ccall((:mpfr_set_d, :libmpfr), Int32, (Ref{BigFloat}, Cdouble, Base.MPFR.MPFRRoundingMode), lo, x, RNDD)
    ccall((:mpfr_set_d, :libmpfr), Int32, (Ref{BigFloat}, Cdouble, Base.MPFR.MPFRRoundingMode), hi, x, RNDU)
    return IV(lo, hi)
end

@inline function iv_from_rat(r::Rational{BigInt}, prec::Int=PREC)
    p = max(prec, max(ndigits(numerator(r), base=2), ndigits(denominator(r), base=2)) + 32)
    nb = BigFloat(numerator(r); precision=p)
    db = BigFloat(denominator(r); precision=p)
    lo = BigFloat(0; precision=prec); hi = BigFloat(0; precision=prec)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), lo, nb, db, RNDD)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hi, nb, db, RNDU)
    return IV(lo, hi)
end

@inline function iv_pi(prec::Int=PREC)
    lo = BigFloat(0; precision=prec); hi = BigFloat(0; precision=prec)
    ccall((:mpfr_const_pi, :libmpfr), Int32, (Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), lo, RNDD)
    ccall((:mpfr_const_pi, :libmpfr), Int32, (Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hi, RNDU)
    return IV(lo, hi)
end

@inline function iv_add(a::IV, b::IV)
    lo = BigFloat(0; precision=PREC); hi = BigFloat(0; precision=PREC)
    ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), lo, a.lo, b.lo, RNDD)
    ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hi, a.hi, b.hi, RNDU)
    return IV(lo, hi)
end

@inline function iv_sub(a::IV, b::IV)
    lo = BigFloat(0; precision=PREC); hi = BigFloat(0; precision=PREC)
    ccall((:mpfr_sub, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), lo, a.lo, b.hi, RNDD)
    ccall((:mpfr_sub, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hi, a.hi, b.lo, RNDU)
    return IV(lo, hi)
end

@inline function iv_neg(a::IV)
    lo = BigFloat(0; precision=PREC); hi = BigFloat(0; precision=PREC)
    ccall((:mpfr_neg, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), lo, a.hi, RNDD)
    ccall((:mpfr_neg, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hi, a.lo, RNDU)
    return IV(lo, hi)
end

@inline function iv_mul(a::IV, b::IV)
    lo = BigFloat(0; precision=PREC); hi = BigFloat(0; precision=PREC)
    if a.lo >= 0
        if b.lo >= 0
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), lo, a.lo, b.lo, RNDD)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hi, a.hi, b.hi, RNDU)
            return IV(lo, hi)
        elseif b.hi <= 0
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), lo, a.hi, b.lo, RNDD)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hi, a.lo, b.hi, RNDU)
            return IV(lo, hi)
        end
    elseif a.hi <= 0
        if b.lo >= 0
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), lo, a.lo, b.hi, RNDD)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hi, a.hi, b.lo, RNDU)
            return IV(lo, hi)
        elseif b.hi <= 0
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), lo, a.hi, b.hi, RNDD)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hi, a.lo, b.lo, RNDU)
            return IV(lo, hi)
        end
    end
    t1 = BigFloat(0; precision=PREC); t2 = BigFloat(0; precision=PREC); t3 = BigFloat(0; precision=PREC); t4 = BigFloat(0; precision=PREC)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, a.lo, b.lo, RNDD)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, a.lo, b.hi, RNDD)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t3, a.hi, b.lo, RNDD)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t4, a.hi, b.hi, RNDD)
    ccall((:mpfr_min, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, t1, t2, RNDD)
    ccall((:mpfr_min, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t3, t3, t4, RNDD)
    ccall((:mpfr_min, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), lo, t1, t3, RNDD)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, a.lo, b.lo, RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, a.lo, b.hi, RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t3, a.hi, b.lo, RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t4, a.hi, b.hi, RNDU)
    ccall((:mpfr_max, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, t1, t2, RNDU)
    ccall((:mpfr_max, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t3, t3, t4, RNDU)
    ccall((:mpfr_max, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hi, t1, t3, RNDU)
    return IV(lo, hi)
end

@inline function iv_mul_ui(a::IV, c::UInt64)
    lo = BigFloat(0; precision=PREC); hi = BigFloat(0; precision=PREC)
    ccall((:mpfr_mul_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), lo, a.lo, Culong(c), RNDD)
    ccall((:mpfr_mul_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), hi, a.hi, Culong(c), RNDU)
    return IV(lo, hi)
end

@inline function iv_div_ui(a::IV, c::UInt64)
    lo = BigFloat(0; precision=PREC); hi = BigFloat(0; precision=PREC)
    ccall((:mpfr_div_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), lo, a.lo, Culong(c), RNDD)
    ccall((:mpfr_div_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), hi, a.hi, Culong(c), RNDU)
    return IV(lo, hi)
end

@inline function iv_div_pos_bf(a::IV, d::BigFloat)
    lo = BigFloat(0; precision=PREC); hi = BigFloat(0; precision=PREC)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), lo, a.lo, d, RNDD)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hi, a.hi, d, RNDU)
    return IV(lo, hi)
end

@inline function iv_div(a::IV, b::IV)
    @assert b.lo > 0 || b.hi < 0
    inv_lo = BigFloat(0; precision=PREC); inv_hi = BigFloat(0; precision=PREC)
    one_bf = BigFloat(1; precision=PREC)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), inv_lo, one_bf, b.hi, RNDD)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), inv_hi, one_bf, b.lo, RNDU)
    return iv_mul(a, IV(inv_lo, inv_hi))
end

@inline function iv_add_err(a::IV, err_hi::BigFloat)
    lo = BigFloat(0; precision=PREC); hi = BigFloat(0; precision=PREC)
    ccall((:mpfr_sub, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), lo, a.lo, err_hi, RNDD)
    ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hi, a.hi, err_hi, RNDU)
    return IV(lo, hi)
end

@inline function iv_sincos_tight(u::IV)
    rad = BigFloat(0; precision=PREC)
    ccall((:mpfr_sub, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), rad, u.hi, u.lo, RNDU)
    sl = BigFloat(0; precision=PREC); sh = BigFloat(0; precision=PREC)
    cl = BigFloat(0; precision=PREC); ch = BigFloat(0; precision=PREC)
    ccall((:mpfr_sin_cos, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), sl, cl, u.lo, RNDD)
    ccall((:mpfr_sin_cos, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), sh, ch, u.lo, RNDU)
    ccall((:mpfr_sub, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), sl, sl, rad, RNDD)
    ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), sh, sh, rad, RNDU)
    ccall((:mpfr_sub, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), cl, cl, rad, RNDD)
    ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), ch, ch, rad, RNDU)
    return IV(sl, sh), IV(cl, ch)
end

struct Cert97a
    T_rat::Rational{BigInt}
    T_iv::IV
    pi_iv::IV
    twopi_iv::IV
    pi_half_iv::IV
    twopiT_iv::IV
    twopi_pow::Vector{IV}
    twopiT_pow_over_pi::Vector{IV}
    fac_bf::Vector{BigFloat}
    ps_rem_coeff::Vector{BigFloat}
    t_iv::Vector{IV}
    c_iv::Vector{IV}
    d_iv::Vector{IV}
    c_nz::Vector{Bool}
    d_nz::Vector{Bool}
    M_even_iv::Vector{IV}
    y_iv::Vector{IV}
    a_iv::Vector{IV}
    MN_hi::BigFloat
    MN_over_Nfac::BigFloat
    B_iv::IV
    B_rat::Rational{BigInt}
end

# Outward-interval Taylor coeffs q[m+1] = Si^(m)(u) / m! for m = 0..N_ORD-1
function iv_si_taylor(u_in::IV, ctx::Cert97a)
    q = Vector{IV}(undef, N_ORD)
    sgn = 1
    u = u_in
    if u.hi < 0
        sgn = -1; u = iv_neg(u)
    elseif u.lo < 0
        umax = max(abs(u.lo), abs(u.hi))
        for m in 0:(N_ORD - 1)
            if isodd(m)
                n = div(m - 1, 2)
                base = iv_div_pos_bf(iv_div_ui(iv_const_d(1.0), UInt64(m)), ctx.fac_bf[m + 1])
                q[m + 1] = iv_add_err(isodd(n) ? iv_neg(base) : base, umax)
            else
                q[m + 1] = iv_add_err(iv_const_d(0.0), umax)
            end
        end
        return q
    end

    # 1. q[1] = Si(u)
    if u.hi <= 60.0
        N = 135
        u2 = iv_mul(u, u)
        term = u; acc = u
        for n in 1:(N - 1)
            term = iv_div_ui(iv_mul(term, u2), UInt64(2*n) * UInt64(2*n + 1))
            t_div = iv_div_ui(term, UInt64(2*n + 1))
            acc = isodd(n) ? iv_sub(acc, t_div) : iv_add(acc, t_div)
        end
        rem_t = iv_div_ui(iv_mul(term, u2), UInt64(2*N) * UInt64(2*N + 1))
        rem_iv = iv_div_ui(rem_t, UInt64(2*N + 1))
        q[1] = iv_add_err(acc, rem_iv.hi)
    else
        K = 28
        inv_u = iv_div(iv_const_d(1.0), u)
        inv_u2 = iv_mul(inv_u, inv_u)
        f_t = inv_u; g_t = inv_u2; f_a = f_t; g_a = g_t
        for k in 1:(K - 1)
            f_t = iv_mul_ui(iv_mul(f_t, inv_u2), UInt64(2*k - 1) * UInt64(2*k))
            g_t = iv_mul_ui(iv_mul(g_t, inv_u2), UInt64(2*k) * UInt64(2*k + 1))
            if isodd(k); f_a = iv_sub(f_a, f_t); g_a = iv_sub(g_a, g_t)
            else;        f_a = iv_add(f_a, f_t); g_a = iv_add(g_a, g_t)
            end
        end
        f_rem = iv_mul_ui(iv_mul(f_t, inv_u2), UInt64(2*K - 1) * UInt64(2*K))
        g_rem = iv_mul_ui(iv_mul(g_t, inv_u2), UInt64(2*K) * UInt64(2*K + 1))
        f_iv = iv_add_err(f_a, f_rem.hi); g_iv = iv_add_err(g_a, g_rem.hi)
        su, cu = iv_sincos_tight(u)
        q[1] = iv_sub(ctx.pi_half_iv, iv_add(iv_mul(f_iv, cu), iv_mul(g_iv, su)))
    end

    # 2. q[2..N_ORD] = Si^(m)(u) / m!
    if u.hi <= 15.0
        N_si = 55
        u2 = iv_mul(u, u)
        for m in 1:(N_ORD - 1)
            n0 = div(m, 2)
            term = (2*n0 + 1 == m) ? iv_const_d(1.0) : u
            acc = iv_const_d(0.0)
            for n in n0:(N_si - 1)
                p2 = 2*n + 1
                if n > n0
                    deg = p2 - m
                    term = iv_div_ui(iv_mul(term, u2), UInt64(deg - 1) * UInt64(deg))
                end
                tdiv = iv_div_ui(term, UInt64(p2))
                acc = isodd(n) ? iv_sub(acc, tdiv) : iv_add(acc, tdiv)
            end
            deg_r = 2*N_si + 1 - m
            rem_t = iv_div_ui(iv_mul(term, u2), UInt64(deg_r - 1) * UInt64(deg_r))
            rem_iv = iv_div_ui(rem_t, UInt64(2*N_si + 1))
            q[m + 1] = iv_div_pos_bf(iv_add_err(acc, rem_iv.hi), ctx.fac_bf[m + 1])
        end
    else
        su, cu = iv_sincos_tight(u)
        nsu = iv_neg(su); ncu = iv_neg(cu)
        inv_u = iv_div(iv_const_d(1.0), u)
        q[2] = iv_mul(su, inv_u)
        for m in 2:(N_ORD - 1)
            r4 = (m - 1) % 4
            sd = r4 == 0 ? su : (r4 == 1 ? cu : (r4 == 2 ? nsu : ncu))
            rhs = iv_sub(iv_div_pos_bf(sd, ctx.fac_bf[m]), iv_mul_ui(q[m], UInt64(m - 1)))
            q[m + 1] = iv_div_ui(iv_mul(rhs, inv_u), UInt64(m))
        end
    end

    if sgn < 0
        for m in 0:2:(N_ORD - 1)
            q[m + 1] = iv_neg(q[m + 1])
        end
    end
    return q
end

function eval_E_taylor(ctx::Cert97a, a_vec::Vector{IV}, x_rat::Rational{BigInt})
    x_iv = iv_from_rat(x_rat)
    w = iv_mul(ctx.twopi_iv, x_iv)
    hc = Vector{IV}(undef, N_ORD)

    if x_rat <= BigInt(1) // BigInt(20)
        w_pow = Vector{IV}(undef, 2*R_MOM + 1)
        w_pow[1] = iv_const_d(1.0)
        for p in 1:(2*R_MOM); w_pow[p + 1] = iv_mul(w_pow[p], w); end
        wT = iv_mul(w, ctx.T_iv)
        for k in 0:(N_ORD - 1)
            acc = iv_const_d(0.0)
            r0 = div(k + 1, 2)
            for r in r0:R_MOM
                p = 2*r - k
                term = iv_mul(iv_div_pos_bf(w_pow[p + 1], ctx.fac_bf[p + 1]), ctx.M_even_iv[r + 1])
                acc = isodd(r) ? iv_sub(acc, term) : iv_add(acc, term)
            end
            hck = iv_mul(acc, iv_div_pos_bf(ctx.twopi_pow[k + 1], ctx.fac_bf[k + 1]))
            p_rem = 2*R_MOM + 2 - k
            rem_fac = BigFloat(1; precision=PREC)
            for q in 1:p_rem
                ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), rem_fac, rem_fac, wT.hi, RNDU)
                ccall((:mpfr_div_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), rem_fac, rem_fac, Culong(q), RNDU)
            end
            rem_err = BigFloat(0; precision=PREC)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), rem_err, rem_fac, ctx.ps_rem_coeff[k + 1], RNDU)
            hc[k + 1] = iv_add_err(hck, rem_err)
        end
    else
        A = [iv_const_d(0.0) for _ in 1:N_ORD]
        B = [iv_const_d(0.0) for _ in 1:N_ORD]
        @inbounds for j in eachindex(ctx.t_iv)
            if !ctx.d_nz[j] && !ctx.c_nz[j]; continue; end
            tj = ctx.t_iv[j]
            sj, cj = iv_sincos_tight(iv_mul(w, tj))
            nsj = iv_neg(sj); ncj = iv_neg(cj)
            tr = iv_const_d(1.0)
            for r in 0:(N_ORD - 1)
                r4 = r % 4
                sn = r4 == 0 ? sj : (r4 == 1 ? cj : (r4 == 2 ? nsj : ncj))
                cs = r4 == 0 ? cj : (r4 == 1 ? nsj : (r4 == 2 ? ncj : sj))
                if ctx.c_nz[j]
                    A[r + 1] = iv_add(A[r + 1], iv_mul(iv_mul(ctx.c_iv[j], tr), sn))
                end
                if ctx.d_nz[j]
                    B[r + 1] = iv_add(B[r + 1], iv_mul(iv_mul(ctx.d_iv[j], tr), cs))
                end
                if r + 1 < N_ORD; tr = iv_mul(tr, tj); end
            end
        end
        invw = Vector{IV}(undef, N_ORD + 2)
        invw[1] = iv_div(iv_const_d(1.0), w)
        for p in 2:(N_ORD + 2); invw[p] = iv_mul(invw[p - 1], invw[1]); end
        for k in 0:(N_ORD - 1)
            acc = iv_const_d(0.0)
            for r in 0:k
                tA = iv_mul(iv_div_pos_bf(A[r + 1], ctx.fac_bf[r + 1]), invw[k - r + 1])
                tB = iv_mul(iv_mul_ui(iv_div_pos_bf(B[r + 1], ctx.fac_bf[r + 1]), UInt64(k - r + 1)), invw[k - r + 2])
                tb = iv_add(tA, tB)
                acc = isodd(k - r) ? iv_sub(acc, tb) : iv_add(acc, tb)
            end
            hc[k + 1] = iv_mul(ctx.twopi_pow[k + 1], iv_mul_ui(acc, UInt64(2)))
        end
    end

    st = [iv_const_d(0.0) for _ in 1:N_ORD]
    @inbounds for k in eachindex(ctx.y_iv)
        up = iv_mul(ctx.twopiT_iv, iv_add(ctx.y_iv[k], x_iv))
        um = iv_mul(ctx.twopiT_iv, iv_sub(ctx.y_iv[k], x_iv))
        qp = iv_si_taylor(up, ctx)
        qm = iv_si_taylor(um, ctx)
        ak = a_vec[k]
        for m in 0:(N_ORD - 1)
            comb = isodd(m) ? iv_sub(qp[m + 1], qm[m + 1]) : iv_add(qp[m + 1], qm[m + 1])
            st[m + 1] = iv_add(st[m + 1], iv_mul(ak, comb))
        end
    end
    E = Vector{IV}(undef, N_ORD)
    for m in 0:(N_ORD - 1)
        E[m + 1] = iv_sub(hc[m + 1], iv_mul(ctx.twopiT_pow_over_pi[m + 1], st[m + 1]))
    end
    return E
end

function certify_segment(ctx::Cert97a, a_vec::Vector{IV}, K_step_iv::IV, B_iv::IV,
                         a_in::Rational{BigInt}, b_in::Rational{BigInt}; max_depth::Int=20)
    stack = Tuple{Rational{BigInt}, Rational{BigInt}, Int}[(a_in, b_in, 0)]
    cells = 0; max_d = 0; worst_ub = 0.0; worst_x = 0.0

    while !isempty(stack)
        a, b, dep = pop!(stack)
        dep > max_d && (max_d = dep)
        m = (a + b) // BigInt(2)
        h_iv = iv_from_rat((b - a) // BigInt(2))
        E = eval_E_taylor(ctx, a_vec, m)
        H0 = iv_add(K_step_iv, E[1])

        if H0.lo >= B_iv.hi || H0.hi <= -B_iv.hi
            return false, cells, max_d, max(abs(Float64(H0.lo)), abs(Float64(H0.hi))), Float64(m)
        end

        c1 = max(abs(E[2].lo), abs(E[2].hi))
        E2_full = iv_mul_ui(E[3], UInt64(2))
        h1 = h_iv.hi
        h2 = BigFloat(0; precision=PREC)
        ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), h2, h1, h1, RNDU)

        dev_hi = BigFloat(0; precision=PREC)
        if E2_full.hi < 0
            t_lin = BigFloat(0; precision=PREC); num_v = BigFloat(0; precision=PREC)
            den_v = BigFloat(0; precision=PREC); q_v = BigFloat(0; precision=PREC)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t_lin, c1, h1, RNDU)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), num_v, c1, c1, RNDU)
            ccall((:mpfr_mul_d, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Cdouble, Base.MPFR.MPFRRoundingMode), den_v, E2_full.hi, -2.0, RNDD)
            ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), q_v, num_v, den_v, RNDU)
            dev_hi = min(t_lin, q_v)
        else
            t1 = BigFloat(0; precision=PREC); t2 = BigFloat(0; precision=PREC)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, c1, h1, RNDU)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, E[3].hi, h2, RNDU)
            ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dev_hi, t1, t2, RNDU)
        end

        dev_lo = BigFloat(0; precision=PREC)
        if E2_full.lo > 0
            t_lin = BigFloat(0; precision=PREC); num_v = BigFloat(0; precision=PREC)
            den_v = BigFloat(0; precision=PREC); q_v = BigFloat(0; precision=PREC)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t_lin, c1, h1, RNDU)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), num_v, c1, c1, RNDU)
            ccall((:mpfr_mul_d, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Cdouble, Base.MPFR.MPFRRoundingMode), den_v, E2_full.lo, 2.0, RNDD)
            ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), q_v, num_v, den_v, RNDU)
            dev_lo = min(t_lin, q_v)
        else
            t1 = BigFloat(0; precision=PREC); t2 = BigFloat(0; precision=PREC); n2 = BigFloat(0; precision=PREC)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, c1, h1, RNDU)
            ccall((:mpfr_neg, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), n2, E[3].lo, RNDU)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, n2, h2, RNDU)
            ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dev_lo, t1, t2, RNDU)
        end

        tail_sum = BigFloat(0; precision=PREC)
        hp = BigFloat(0; precision=PREC); term = BigFloat(0; precision=PREC)
        ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hp, h2, h1, RNDU)
        for k in 3:(N_ORD - 1)
            ck = max(abs(E[k + 1].lo), abs(E[k + 1].hi))
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), term, ck, hp, RNDU)
            ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), tail_sum, tail_sum, term, RNDU)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), hp, hp, h1, RNDU)
        end
        rem = BigFloat(0; precision=PREC)
        ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), rem, ctx.MN_over_Nfac, hp, RNDU)
        ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), tail_sum, tail_sum, rem, RNDU)

        ub_pos = BigFloat(0; precision=PREC); ub_neg = BigFloat(0; precision=PREC); neg_lo = BigFloat(0; precision=PREC)
        ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), ub_pos, H0.hi, dev_hi, RNDU)
        ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), ub_pos, ub_pos, tail_sum, RNDU)
        ccall((:mpfr_neg, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), neg_lo, H0.lo, RNDU)
        ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), ub_neg, neg_lo, dev_lo, RNDU)
        ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), ub_neg, ub_neg, tail_sum, RNDU)

        if ub_pos < B_iv.lo && ub_neg < B_iv.lo
            cells += 1
            cur_u = max(Float64(ub_pos), Float64(ub_neg))
            if cur_u > worst_ub; worst_ub = cur_u; worst_x = Float64(m); end
            continue
        end
        if dep >= max_depth
            return false, cells, max_d, max(Float64(ub_pos), Float64(ub_neg)), Float64(m)
        end
        push!(stack, (m, b, dep + 1))
        push!(stack, (a, m, dep + 1))
    end
    return true, cells, max_d, worst_ub, worst_x
end

function parse_rat(s::AbstractString)
    sp = split(strip(s), "/")
    return length(sp) == 2 ? (parse(BigInt, sp[1]) // parse(BigInt, sp[2])) : (parse(BigInt, sp[1]) // BigInt(1))
end

function build_ctx(knots_r::Vector{Rational{BigInt}}, split_mask::Vector{Bool},
                   p_r::Vector{Rational{BigInt}}, li::Vector{Int}, ri::Vector{Int},
                   y_r::Vector{Rational{BigInt}}, a_r::Vector{Rational{BigInt}},
                   B_rat::Rational{BigInt})
    M = length(knots_r) - 1
    T_rat = knots_r[end]
    pi_iv = iv_pi()
    twopi_iv = iv_mul_ui(pi_iv, UInt64(2))
    pi_half_iv = iv_div_ui(pi_iv, UInt64(2))
    inv_pi_iv = iv_div(iv_const_d(1.0), pi_iv)
    T_iv = iv_from_rat(T_rat)
    twopiT_iv = iv_mul(twopi_iv, T_iv)

    # Exact factorials in 512-bit BigFloat (bit-for-bit exact up to 84!)
    fac_bf = Vector{BigFloat}(undef, 2*R_MOM + 5)
    fac_bf[1] = BigFloat(1; precision=512)
    for k in 1:(2*R_MOM + 4)
        fac_bf[k + 1] = BigFloat(factorial(big(k)); precision=512)
    end

    twopi_pow = Vector{IV}(undef, N_ORD)
    twopiT_pow_over_pi = Vector{IV}(undef, N_ORD)
    ps_rem_coeff = Vector{BigFloat}(undef, N_ORD)
    for k in 0:(N_ORD - 1)
        twopi_pow[k + 1] = (k == 0) ? iv_const_d(1.0) : iv_mul(twopi_pow[k], twopi_iv)
        twopiT_pow_over_pi[k + 1] = (k == 0) ? inv_pi_iv : iv_mul(twopiT_pow_over_pi[k], twopiT_iv)
        rc = BigFloat(0; precision=PREC)
        ccall((:mpfr_mul_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), rc, twopi_pow[k + 1].hi, Culong(12), RNDU)
        for _ in 0:k
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), rc, rc, T_iv.hi, RNDU)
        end
        ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), rc, rc, fac_bf[k + 1], RNDU)
        ps_rem_coeff[k + 1] = rc
    end

    c_r = zeros(Rational{BigInt}, M + 1)
    d_r = zeros(Rational{BigInt}, M + 1)
    slopes = [(p_r[ri[j]] - p_r[li[j]]) // (knots_r[j + 1] - knots_r[j]) for j in 1:M]
    c_r[1] = (BigInt(1) // BigInt(1)) - p_r[li[1]]
    d_r[1] = -slopes[1]
    for j in 2:M
        c_r[j] = split_mask[j] ? (p_r[ri[j - 1]] - p_r[li[j]]) : (BigInt(0) // BigInt(1))
        d_r[j] = slopes[j - 1] - slopes[j]
    end
    c_r[M + 1] = p_r[ri[M]]
    d_r[M + 1] = slopes[M]

    # Exact Rational{BigInt} even moments M_{2r} (r = 0..R_MOM)
    M_even_iv = Vector{IV}(undef, R_MOM + 1)
    pow_t = copy(knots_r)
    t2_r = [knots_r[j]^2 for j in 1:(M + 1)]
    for r in 0:R_MOM
        k = 2 * r
        acc = BigInt(2) // BigInt(k + 1)
        for j in 1:M
            a = knots_r[j]; b = knots_r[j + 1]; h = b - a
            i1 = (pow_t[j + 1] - pow_t[j]) // BigInt(k + 1)
            i2 = (pow_t[j + 1] * b - pow_t[j] * a) // BigInt(k + 2)
            seg = ((p_r[li[j]] * b - p_r[ri[j]] * a) * i1 + (p_r[ri[j]] - p_r[li[j]]) * i2) // h
            acc += BigInt(2) * seg
        end
        M_even_iv[r + 1] = iv_from_rat(acc)
        if r < R_MOM
            for j in 1:(M + 1); pow_t[j] *= t2_r[j]; end
        end
    end

    # Exact global M_N >= sup |E^(N)(x)|
    momN_r = BigInt(1) // BigInt(N_ORD + 1)
    for j in 1:M
        mp = max(abs(p_r[li[j]]), abs(p_r[ri[j]]))
        momN_r += mp * (knots_r[j + 1]^(N_ORD + 1) - knots_r[j]^(N_ORD + 1)) // BigInt(N_ORD + 1)
    end
    sum_abs_a_r = sum(abs.(a_r))
    momN_iv = iv_from_rat(momN_r)
    sum_a_iv = iv_from_rat(sum_abs_a_r)
    twopiN = iv_mul(twopi_pow[N_ORD], twopi_iv)
    hcN = iv_mul(iv_mul_ui(twopiN, UInt64(2)), momN_iv)
    twopiTN = iv_const_d(1.0)
    for _ in 1:N_ORD; twopiTN = iv_mul(twopiTN, twopiT_iv); end
    sN = iv_mul(iv_div_ui(iv_mul(iv_mul_ui(twopiTN, UInt64(2)), inv_pi_iv), UInt64(N_ORD)), sum_a_iv)
    MN_iv = iv_add(hcN, sN)
    MN_over_Nfac = BigFloat(0; precision=PREC)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode),
          MN_over_Nfac, MN_iv.hi, fac_bf[N_ORD + 1], RNDU)

    t_iv = [iv_from_rat(tr) for tr in knots_r]
    c_iv = [iv_from_rat(v) for v in c_r]
    d_iv = [iv_from_rat(v) for v in d_r]
    c_nz = [v != 0 for v in c_r]
    d_nz = [v != 0 for v in d_r]
    y_iv = [iv_from_rat(v) for v in y_r]
    a_iv = [iv_from_rat(v) for v in a_r]
    return Cert97a(T_rat, T_iv, pi_iv, twopi_iv, pi_half_iv, twopiT_iv, twopi_pow, twopiT_pow_over_pi,
                   fac_bf, ps_rem_coeff, t_iv, c_iv, d_iv, c_nz, d_nz, M_even_iv, y_iv, a_iv,
                   MN_iv.hi, MN_over_Nfac, iv_from_rat(B_rat), B_rat), c_r, d_r
end

function certify_full(ctx::Cert97a, y_r::Vector{Rational{BigInt}}, a_r::Vector{Rational{BigInt}}, X_max_r::Rational{BigInt})
    edges = vcat([BigInt(0) // BigInt(1)], y_r, [X_max_r])
    tasks = Tuple{Rational{BigInt}, Rational{BigInt}, IV}[]
    for s in 1:(length(edges) - 1)
        ea = edges[s]; eb = edges[s + 1]
        K_rat = (s <= length(a_r)) ? sum(a_r[s:end]) : (BigInt(0) // BigInt(1))
        K_iv = iv_from_rat(K_rat)
        n_sub = max(2, ceil(Int, Float64(eb - ea) / 0.08))
        step = (eb - ea) // BigInt(n_sub)
        for j in 1:n_sub
            sa = ea + BigInt(j - 1) * step
            sb = (j == n_sub) ? eb : (ea + BigInt(j) * step)
            push!(tasks, (sa, sb, K_iv))
        end
    end
    nt = length(tasks)
    oks = Vector{Bool}(undef, nt); cs = Vector{Int}(undef, nt); ds = Vector{Int}(undef, nt)
    wubs = Vector{Float64}(undef, nt); wxs = Vector{Float64}(undef, nt)
    Threads.@threads for idx in 1:nt
        sa, sb, Kiv = tasks[idx]
        oks[idx], cs[idx], ds[idx], wubs[idx], wxs[idx] = certify_segment(ctx, ctx.a_iv, Kiv, ctx.B_iv, sa, sb; max_depth=20)
    end
    wi = argmax(wubs)
    return all(oks), sum(cs), maximum(ds), wubs[wi], wxs[wi]
end

function main()
    t0 = time()
    cert_path = ARGS[1]
    out_rcpt = length(ARGS) >= 2 ? ARGS[2] : ""
    raw_bytes = read(cert_path)
    cert_sha = bytes2hex(sha256(raw_bytes))
    data = JSON3.read(String(raw_bytes))

    knots_r = [parse_rat(s) for s in data["knots_rat"]]
    split_mask = Bool[b for b in data["split_mask"]]
    p_r = [parse_rat(s) for s in data["p_rat"]]
    li = Int[i + 1 for i in data["left_idx"]]
    ri = Int[i + 1 for i in data["right_idx"]]
    y_r = [parse_rat(s) for s in data["y_jumps_rat"]]
    a_r = [parse_rat(s) for s in data["a_rat"]]
    X_max_r = parse_rat(data["x_max_rat"])
    B_rat = parse_rat(data["B_bound_rat"])
    @printf("[SHA256] %s\n", cert_sha)
    @printf("[LOAD] M=%d n_p=%d splits=%d L=%d T=%s X_max=%s B*=%s (%.13f) TaylorOrder=%d\n",
            length(knots_r)-1, length(p_r), count(split_mask), length(y_r),
            string(knots_r[end]), string(X_max_r), string(B_rat), Float64(B_rat), N_ORD)

    # 1. Exact Rational Admissibility Proof
    @assert knots_r[1] == (BigInt(1) // BigInt(1))
    @assert all(knots_r[j + 1] > knots_r[j] for j in 1:(length(knots_r) - 1))
    @assert all(y_r[k + 1] > y_r[k] for k in 1:(length(y_r) - 1)) && y_r[1] > 0 && y_r[end] < X_max_r
    p_adm = all((BigInt(-3) // BigInt(1)) <= v <= (BigInt(1) // BigInt(1)) for v in p_r)
    sum_a_r = sum(abs.(a_r))
    pi_iv = iv_pi()
    T_iv = iv_from_rat(knots_r[end])
    piT_lo = iv_mul(pi_iv, T_iv).lo
    sum_a_hi = iv_from_rat(sum_a_r).hi
    tail_adm = (sum_a_hi < piT_lo)
    @printf("[ADMISSIBLE] p in [-3,1]: %s | sum|a|=%.6f < pi*T=%.6f: %s\n",
            string(p_adm), Float64(sum_a_hi), Float64(piT_lo), string(tail_adm))
    @assert p_adm && tail_adm

    ctx, c_r, d_r = build_ctx(knots_r, split_mask, p_r, li, ri, y_r, a_r, B_rat)
    qa = iv_si_taylor(iv_from_rat(BigInt(60)//BigInt(1)), ctx)
    qb = iv_si_taylor(iv_from_rat(BigInt(60000001)//BigInt(1000000)), ctx)
    @assert qa[1].hi - qa[1].lo < 1e-25 && qb[1].hi - qb[1].lo < 1e-25
    @printf("[SI SELF-TEST] Si(60)=[%.15f, w=%.1e] | Si(60.000001)=[%.15f, w=%.1e] PASS!\n",
            Float64(qa[1].lo), Float64(qa[1].hi - qa[1].lo), Float64(qb[1].lo), Float64(qb[1].hi - qb[1].lo))
    @printf("[DERIVATIVE] Exact global M_%d <= %.6e (M_%d/%d! <= %.6e)\n",
            N_ORD, Float64(ctx.MN_hi), N_ORD, N_ORD, Float64(ctx.MN_over_Nfac))

    # 2. Exact Rational 2-Term IBP + Stieltjes Tail Bound for ALL x >= X_max
    sum_c_iv = iv_from_rat(sum(abs.(c_r)))
    sum_d_iv = iv_from_rat(sum(abs.(d_r)))
    X_iv = iv_from_rat(X_max_r)
    piX = iv_mul(pi_iv, X_iv)
    term1 = iv_div(sum_c_iv, piX)
    term2 = iv_div(sum_d_iv, iv_mul_ui(iv_mul(piX, piX), UInt64(2)))
    pi2T = iv_mul(iv_mul(pi_iv, pi_iv), T_iv)
    sine_tail_acc = iv_const_d(0.0)
    for k in eachindex(y_r)
        ak_abs = iv_from_rat(abs(a_r[k]))
        inv_m = iv_div(iv_const_d(1.0), iv_sub(X_iv, ctx.y_iv[k]))
        inv_p = iv_div(iv_const_d(1.0), iv_add(X_iv, ctx.y_iv[k]))
        sine_tail_acc = iv_add(sine_tail_acc, iv_mul(ak_abs, iv_add(inv_m, inv_p)))
    end
    term3 = iv_div(sine_tail_acc, pi2T)
    tail_ub_iv = iv_add(iv_add(term1, term2), term3)
    tail_ok = (tail_ub_iv.hi < ctx.B_iv.lo)
    @printf("[TAIL x >= %s] |h(x)| <= %.6f (jump=%.4f + slope=%.4f + sine=%.5f) < %.10f: %s\n",
            string(X_max_r), Float64(tail_ub_iv.hi), Float64(term1.hi), Float64(term2.hi), Float64(term3.hi), Float64(B_rat), string(tail_ok))
    @assert tail_ok

    # 3. Full Outward-Interval Order-12 Taylor-Model Certification on [0, X_max]
    t_c = time()
    ok_main, tot_cells, max_d, worst_ub, worst_x = certify_full(ctx, y_r, a_r, X_max_r)
    @printf("[MAIN [0, %s] JULIA GMP+MPFR ORDER-%d TAYLOR-MODEL] ok=%s cells=%d maxDepth=%d worst_ub=%.13f (@x=%.5f) (%.2fs)\n",
            string(X_max_r), N_ORD, string(ok_main), tot_cells, max_d, worst_ub, worst_x, time() - t_c)
    @assert ok_main

    # 4. Exact Rational Bound Comparison vs [Du2026-97a]
    C97_rat = denominator(B_rat) // numerator(B_rat)
    beats_du = (B_rat < B_DU_RAT) && (C97_rat > C97_DU_RAT)
    @printf("[BOUND] C^+(4) <= %s (margin=%+.3e) | C_{97a} >= %s (%.16f, margin=%+.3e) BEATS=%s\n",
            string(B_rat), Float64(B_rat - B_DU_RAT), string(C97_rat), Float64(C97_rat),
            Float64(C97_rat - C97_DU_RAT), string(beats_du))
    @assert beats_du

    # 5. 4/4 Adversarial Negative Controls
    ok_nc1, _, _, _, _ = certify_segment(ctx, ctx.a_iv, iv_from_rat(sum(a_r)),
                                         iv_from_rat(BigInt(1175017548) // BigInt(10)^9),
                                         BigInt(0)//BigInt(1), BigInt(1)//BigInt(10); max_depth=14)
    nc1_rej = !ok_nc1
    p_bad = copy(p_r); p_bad[1] = (BigInt(-3) // BigInt(1)) - (BigInt(1) // BigInt(10)^10)
    nc2_rej = !all((BigInt(-3) // BigInt(1)) <= v <= (BigInt(1) // BigInt(1)) for v in p_bad)
    nc3_rej = !(iv_from_rat(BigInt(3) * sum_a_r).hi < piT_lo)
    a_bad_r = copy(a_r); a_bad_r[1] = -a_bad_r[1]
    a_bad_iv = [iv_from_rat(v) for v in a_bad_r]
    ok_nc4, _, _, _, _ = certify_segment(ctx, a_bad_iv, iv_from_rat(sum(a_bad_r)), ctx.B_iv,
                                         BigInt(0)//BigInt(1), BigInt(1)//BigInt(10); max_depth=12)
    nc4_rej = !ok_nc4
    @printf("[NC1 B<opt] rej=%s | [NC2 p<-3] rej=%s | [NC3 sum|a|>piT] rej=%s | [NC4 flip a_1] rej=%s\n",
            string(nc1_rej), string(nc2_rej), string(nc3_rej), string(nc4_rej))
    all_ok = ok_main && tail_ok && p_adm && tail_adm && beats_du && nc1_rej && nc2_rej && nc3_rej && nc4_rej
    elapsed = time() - t0
    @printf("=== ENGINE 1 (JULIA GMP + 192-BIT C-MPFR ORDER-%d TAYLOR-MODEL): %s in %.2fs ===\n",
            N_ORD, all_ok ? "PASS (ALL 4/4 NC REJECTED!)" : "FAIL", elapsed)
    @assert all_ok

    if !isempty(out_rcpt)
        open(out_rcpt, "w") do io
            JSON3.write(io, Dict(
                "engine" => "Engine 1: Standalone Julia GMP Exact Rationals + 192-bit Directed-Rounding C-MPFR Order-$(N_ORD) Taylor-Model",
                "status" => "PASS",
                "cert_sha256" => cert_sha,
                "B_bound_num" => string(numerator(B_rat)), "B_bound_den" => string(denominator(B_rat)),
                "C97a_lb_num" => string(numerator(C97_rat)), "C97a_lb_den" => string(denominator(C97_rat)),
                "C97a_lb_decimal" => @sprintf("%.16f", Float64(C97_rat)),
                "margin_C4_vs_Du2026_97a" => @sprintf("%+.4e", Float64(B_rat - B_DU_RAT)),
                "margin_C97a_vs_Du2026_97a" => @sprintf("%+.4e", Float64(C97_rat - C97_DU_RAT)),
                "sum_abs_a_upper" => @sprintf("%.6f", Float64(sum_a_hi)),
                "pi_T_lower" => @sprintf("%.6f", Float64(piT_lo)),
                "tail_x_max" => string(X_max_r),
                "tail_upper_bound" => @sprintf("%.6f", Float64(tail_ub_iv.hi)),
                "taylor_order" => N_ORD,
                "global_M12_upper" => @sprintf("%.6e", Float64(ctx.MN_hi)),
                "taylor_model_cells" => tot_cells,
                "max_depth" => max_d,
                "worst_enclosure_ub" => @sprintf("%.13f", worst_ub),
                "worst_enclosure_x" => @sprintf("%.6f", worst_x),
                "negative_controls_rejected" => Dict("NC1" => nc1_rej, "NC2" => nc2_rej, "NC3" => nc3_rej, "NC4" => nc4_rej),
                "elapsed_sec" => round(elapsed; digits=2)
            ))
        end
        @printf("Saved receipt: %s\n", out_rcpt)
    end
end

main()
