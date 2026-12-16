#!/usr/bin/env julia
#=
Independent Engine 2 Zero-Float Outward-Rounded Verifier for C_12a Lower Bound (WR #48).
Completely independent from Python Engine 1:
  - Uses DECIMAL BigInt fixed-point at scale D = 10^36 (vs Python's binary 2^80).
  - Computes pi via Størmer's formula: pi = 24*atan(1/8) + 8*atan(1/57) + 4*atan(1/239).
  - Uses u <= 1/8 scaling and degree-25 alternating Taylor for exp(-x), degree-33 for sin/cos.
  - ZERO @assert statements; ZERO floating-point arithmetic; ZERO external packages (pure Base + JSON-free parser).
  - Calibrates [Gu2026] (> 0.66575), verifies c12a_lb_cert.json, and rejects 6/6 negative controls.
=#

const DEC_DIGITS = 36
const ONE = big(10)^DEC_DIGITS
const ZERO_B = big(0)

@inline function fail(msg::AbstractString)
    error("VERIFY_FAIL: " * msg)
end

@inline function div_dn(a::BigInt, b::BigInt)::BigInt
    b <= 0 && fail("Non-positive denominator in div_dn")
    return fld(a, b)
end

@inline function div_up(a::BigInt, b::BigInt)::BigInt
    b <= 0 && fail("Non-positive denominator in div_up")
    return cld(a, b)
end

@inline function mul_dn(a::BigInt, b::BigInt)::BigInt
    return fld(a * b, ONE)
end

@inline function mul_up(a::BigInt, b::BigInt)::BigInt
    return cld(a * b, ONE)
end

@inline function fdiv_dn(a::BigInt, b::BigInt)::BigInt
    b <= 0 && fail("Non-positive denominator in fdiv_dn")
    return fld(a * ONE, b)
end

@inline function fdiv_up(a::BigInt, b::BigInt)::BigInt
    b <= 0 && fail("Non-positive denominator in fdiv_up")
    return cld(a * ONE, b)
end

@inline function sqrt_dn(x::BigInt)::BigInt
    x < 0 && fail("Negative argument in sqrt_dn")
    return isqrt(x * ONE)
end

@inline function sqrt_up(x::BigInt)::BigInt
    x < 0 && fail("Negative argument in sqrt_up")
    n = x * ONE
    r = isqrt(n)
    return r * r == n ? r : r + 1
end

function parse_rat(s::AbstractString)::Rational{BigInt}
    ss = strip(s)
    if occursin('/', ss)
        parts = split(ss, '/')
        length(parts) == 2 || fail("Bad rational string: $ss")
        return parse(BigInt, strip(parts[1])) // parse(BigInt, strip(parts[2]))
    else
        return parse(BigInt, ss) // big(1)
    end
end

@inline frac_lo(q::Rational{BigInt})::BigInt = fld(numerator(q) * ONE, denominator(q))
@inline frac_up(q::Rational{BigInt})::BigInt = cld(numerator(q) * ONE, denominator(q))

function fmt_dec(x::BigInt, show_digits::Int=12)::String
    neg = x < 0
    ax = neg ? -x : x
    ip = div(ax, ONE)
    rem = ax - ip * ONE
    scale = big(10)^show_digits
    fp = div(rem * scale, ONE)
    return (neg ? "-" : "") * string(ip) * "." * lpad(string(fp), show_digits, '0')
end

# Størmer formula: pi = 24*atan(1/8) + 8*atan(1/57) + 4*atan(1/239)
function compute_pi_stormer()
    S = big(10)^(DEC_DIGITS + 10)
    function atan_inv(m::Int, npairs::Int)
        mb = big(m)
        m2 = mb * mb
        lo = big(0)
        hi = big(0)
        p = mb
        for k in 0:(2 * npairs - 1)
            d = big(2 * k + 1) * p
            if iseven(k)
                lo += fld(S, d)
                hi += cld(S, d)
            else
                lo -= cld(S, d)
                hi -= fld(S, d)
            end
            p *= m2
        end
        dnext = big(4 * npairs + 1) * p
        hi += cld(S, dnext)
        return lo, hi
    end
    a8_l, a8_h = atan_inv(8, 28)
    a57_l, a57_h = atan_inv(57, 15)
    a239_l, a239_h = atan_inv(239, 12)
    pl = 24 * a8_l + 8 * a57_l + 4 * a239_l
    ph = 24 * a8_h + 8 * a57_h + 4 * a239_h
    sh = big(10)^10
    return fld(pl, sh), cld(ph, sh)
end

const PI_LO, PI_HI = compute_pi_stormer()
const SQRT_PI_LO = sqrt_dn(PI_LO)
const SQRT_PI_HI = sqrt_up(PI_HI)

const EXTRA_SC = big(10)^10
const ONE_EX = ONE * EXTRA_SC

function sin_cos_pt(x::BigInt)
    xe = x * EXTRA_SC
    x2_l = fld(xe * xe, ONE_EX)
    x2_h = cld(xe * xe, ONE_EX)

    # cos to k=33 (odd -> negative last term, add positive k=34 remainder)
    c_l = ONE_EX; c_h = ONE_EX
    t_l = ONE_EX; t_h = ONE_EX
    for k in 1:33
        d = big((2 * k - 1) * (2 * k))
        t_l = fld(fld(t_l * x2_l, ONE_EX), d)
        t_h = cld(cld(t_h * x2_h, ONE_EX), d)
        if isodd(k)
            c_l -= t_h; c_h -= t_l
        else
            c_l += t_l; c_h += t_h
        end
    end
    rem_c = cld(cld(t_h * x2_h, ONE_EX), big(67 * 68))
    c_h += rem_c

    s_l = xe; s_h = xe
    t_l = xe; t_h = xe
    for k in 1:33
        d = big((2 * k) * (2 * k + 1))
        t_l = fld(fld(t_l * x2_l, ONE_EX), d)
        t_h = cld(cld(t_h * x2_h, ONE_EX), d)
        if isodd(k)
            s_l -= t_h; s_h -= t_l
        else
            s_l += t_l; s_h += t_h
        end
    end
    rem_s = cld(cld(t_h * x2_h, ONE_EX), big(68 * 69))
    s_h += rem_s

    return (
        max(-ONE, fld(s_l, EXTRA_SC)),
        min(ONE, cld(s_h, EXTRA_SC)),
        max(-ONE, fld(c_l, EXTRA_SC)),
        min(ONE, cld(c_h, EXTRA_SC)),
    )
end

function sin_cos_bounds(x_lo::BigInt, x_hi::BigInt)
    if x_lo == x_hi
        return sin_cos_pt(x_lo)
    end
    s1_l, s1_h, c1_l, c1_h = sin_cos_pt(x_lo)
    s2_l, s2_h, c2_l, c2_h = sin_cos_pt(x_hi)
    s_l = min(s1_l, s2_l); s_h = max(s1_h, s2_h)
    c_l = min(c1_l, c2_l); c_h = max(c1_h, c2_h)
    hp_l = fld(PI_LO, 2); hp_h = cld(PI_HI, 2)
    if x_lo <= hp_h && x_hi >= hp_l; s_h = ONE; end
    thp_l = fld(3 * PI_LO, 2); thp_h = cld(3 * PI_HI, 2)
    if x_lo <= thp_h && x_hi >= thp_l; s_l = -ONE; end
    if x_lo <= PI_HI && x_hi >= PI_LO; c_l = -ONE; end
    if x_lo <= 2 * PI_HI && x_hi >= 2 * PI_LO; c_h = ONE; end
    return s_l, s_h, c_l, c_h
end

function acos_lo(y_hi::BigInt)::BigInt
    y_hi >= ONE && return ZERO_B
    y_hi <= 0 && return fld(PI_LO, 2)
    lo = ZERO_B
    hi = fld(PI_LO, 2)
    for _ in 1:96
        mid = fld(lo + hi, 2)
        _, _, c_l, _ = sin_cos_pt(mid)
        if c_l >= y_hi
            lo = mid
        else
            hi = mid
        end
    end
    return lo
end

function exp_neg_pt(x::BigInt)
    x <= 0 && return ONE, ONE
    m = 0
    thresh = fld(ONE, 8)
    while fld(x, big(1) << m) > thresh
        m += 1
    end
    pow2 = big(1) << m
    u_l = fld(x * EXTRA_SC, pow2)
    u_h = cld(x * EXTRA_SC, pow2)
    s_l = ONE_EX; s_h = ONE_EX
    t_l = ONE_EX; t_h = ONE_EX
    for k in 1:25
        kb = big(k)
        t_l = fld(fld(t_l * u_l, ONE_EX), kb)
        t_h = cld(cld(t_h * u_h, ONE_EX), kb)
        if isodd(k)
            s_l -= t_h; s_h -= t_l
        else
            s_l += t_l; s_h += t_h
        end
    end
    s_h += cld(cld(t_h * u_h, ONE_EX), big(26))
    s_l < 0 && (s_l = ZERO_B)
    for _ in 1:m
        s_l = fld(s_l * s_l, ONE_EX)
        s_h = cld(s_h * s_h, ONE_EX)
    end
    return fld(s_l, EXTRA_SC), cld(s_h, EXTRA_SC)
end

function exp_neg_bounds(x_lo::BigInt, x_hi::BigInt)
    lo, _ = exp_neg_pt(x_hi)
    _, hi = exp_neg_pt(x_lo)
    return lo, hi
end

function build_M_coeffs(K::Int)
    c = big(1) // big(1)
    c2 = Vector{Rational{BigInt}}(undef, K + 2)
    c2[1] = big(1) // big(1)
    for k in 1:(K + 1)
        c = k > 1 ? c * (big(2 * k - 3) // big(2 * k)) : (big(1) // big(2))
        c2[k + 1] = c * c
    end
    return c2
end

function M_series_bounds(r_lo::BigInt, r_hi::BigInt, c2::Vector{Rational{BigInt}}, K::Int)
    r2_l = mul_dn(r_lo, r_lo)
    r2_h = min(ONE, mul_up(r_hi, r_hi))
    s_l = ONE
    rp_l = ONE
    for k in 1:K
        rp_l = mul_dn(rp_l, r2_l)
        ck = c2[k + 1]
        s_l += fld(numerator(ck) * rp_l, denominator(ck))
    end
    s_h = ONE
    s_diff_l = ZERO_B
    rp_h = ONE
    for k in 1:K
        rp_h = mul_up(rp_h, r2_h)
        ck = c2[k + 1]
        s_h += cld(numerator(ck) * rp_h, denominator(ck))
        if rp_h < ONE
            s_diff_l += fld(numerator(ck) * (ONE - rp_h), denominator(ck))
        end
    end
    ub2 = fdiv_up(4 * ONE, PI_LO) - s_diff_l
    if r2_h < ONE
        ck1 = c2[K + 2]
        rp_next = mul_up(rp_h, r2_h)
        tail_h = cld(numerator(ck1) * rp_next * ONE, denominator(ck1) * (ONE - r2_h))
        return s_l, min(s_h + tail_h, ub2)
    else
        return s_l, ub2
    end
end

function eval_I_half_exact(x::BigInt, two_nu::Int, K_series::Int)
    x <= 0 && return ZERO_B, ZERO_B
    e_l, e_h = exp_neg_pt(x)
    sx_l = sqrt_dn(x); sx_h = sqrt_up(x)
    p_int = div(two_nu - 1, 2)
    xp_l = ONE; xp_h = ONE
    for _ in 1:p_int
        xp_l = mul_dn(xp_l, x)
        xp_h = mul_up(xp_h, x)
    end
    xnu_l = mul_dn(xp_l, sx_l)
    xnu_h = mul_up(xp_h, sx_h)

    xe = x * EXTRA_SC
    t_l = fld(2 * ONE_EX, big(two_nu))
    t_h = cld(2 * ONE_EX, big(two_nu))
    sum_l = t_l; sum_h = t_h
    for k in 1:K_series
        d = big(two_nu + 2 * k)
        t_l = fld(fld(t_l * 2 * xe, ONE_EX), d)
        t_h = cld(cld(t_h * 2 * xe, ONE_EX), d)
        sum_l += t_l; sum_h += t_h
    end
    d_next = big(two_nu + 2 * (K_series + 1))
    2 * xe >= d_next * ONE_EX && fail("Gamma series K too small")
    sum_h += cld(t_h * 2 * xe, d_next * ONE_EX - 2 * xe)

    S_l = fld(sum_l, EXTRA_SC)
    S_h = cld(sum_h, EXTRA_SC)
    I_l = mul_dn(mul_dn(e_l, xnu_l), S_l)
    I_h = mul_up(mul_up(e_h, xnu_h), S_h)

    g_l = two_nu == 7 ? fld(15 * SQRT_PI_LO, 8) : fld(105 * SQRT_PI_LO, 16)
    g_h = two_nu == 7 ? cld(15 * SQRT_PI_HI, 8) : cld(105 * SQRT_PI_HI, 16)
    I_h > g_h && (I_h = g_h)
    nm1 = fld(big(two_nu - 2) * ONE, 2)
    if x > nm1
        tail_h = fdiv_up(mul_up(xnu_h, e_h), x - nm1)
        if g_l > tail_h && g_l - tail_h > I_l
            I_l = g_l - tail_h
        end
    end
    return I_l, I_h
end

struct GammaTable
    xmax::Int
    step_inv::Int
    n_pts::Int
    g7_l::BigInt; g7_h::BigInt
    g9_l::BigInt; g9_h::BigInt
    I7_l::Vector{BigInt}; I7_h::Vector{BigInt}
    I9_l::Vector{BigInt}; I9_h::Vector{BigInt}
    f7_l::Vector{BigInt}; f7_h::Vector{BigInt}
    f9_l::Vector{BigInt}; f9_h::Vector{BigInt}
end

function build_gamma_table(xmax::Int, step_inv::Int, K_series::Int)
    isodd(step_inv) && fail("step_inv must be even")
    n_pts = xmax * step_inv
    g7_l = fld(15 * SQRT_PI_LO, 8); g7_h = cld(15 * SQRT_PI_HI, 8)
    g9_l = fld(105 * SQRT_PI_LO, 16); g9_h = cld(105 * SQRT_PI_HI, 16)
    I7_l = Vector{BigInt}(undef, n_pts + 1); I7_h = Vector{BigInt}(undef, n_pts + 1)
    I9_l = Vector{BigInt}(undef, n_pts + 1); I9_h = Vector{BigInt}(undef, n_pts + 1)
    f7_l = Vector{BigInt}(undef, n_pts + 1); f7_h = Vector{BigInt}(undef, n_pts + 1)
    f9_l = Vector{BigInt}(undef, n_pts + 1); f9_h = Vector{BigInt}(undef, n_pts + 1)
    si = big(step_inv)
    for m in 0:n_pts
        xl = fld(big(m) * ONE, si)
        xh = cld(big(m) * ONE, si)
        I7_l[m+1], _ = eval_I_half_exact(xl, 7, K_series)
        _, I7_h[m+1] = eval_I_half_exact(xh, 7, K_series)
        I9_l[m+1], _ = eval_I_half_exact(xl, 9, K_series)
        _, I9_h[m+1] = eval_I_half_exact(xh, 9, K_series)
        el, eh = exp_neg_bounds(xl, xh)
        sxl = sqrt_dn(xl); sxh = sqrt_up(xh)
        x52l = mul_dn(mul_dn(xl, xl), sxl)
        x52h = mul_up(mul_up(xh, xh), sxh)
        f7_l[m+1] = mul_dn(x52l, el)
        f7_h[m+1] = mul_up(x52h, eh)
        f9_l[m+1] = mul_dn(mul_dn(x52l, xl), el)
        f9_h[m+1] = mul_up(mul_up(x52h, xh), eh)
    end
    return GammaTable(xmax, step_inv, n_pts, g7_l, g7_h, g9_l, g9_h,
                      I7_l, I7_h, I9_l, I9_h, f7_l, f7_h, f9_l, f9_h)
end

@inline function lookup_lo(x::BigInt, I_l::Vector{BigInt}, f_l::Vector{BigInt}, gt::GammaTable)::BigInt
    x <= 0 && return ZERO_B
    si = big(gt.step_inv)
    idx = Int(fld(x * si, ONE))
    idx >= gt.n_pts && return I_l[gt.n_pts + 1]
    x_node_h = cld(big(idx) * ONE, si)
    dx_l = x > x_node_h ? x - x_node_h : ZERO_B
    fmin = min(f_l[idx + 1], f_l[idx + 2])
    return I_l[idx + 1] + mul_dn(dx_l, fmin)
end

@inline function lookup_hi(x::BigInt, I_h::Vector{BigInt}, f_h::Vector{BigInt}, g_h::BigInt, gt::GammaTable)::BigInt
    x <= 0 && return ZERO_B
    si = big(gt.step_inv)
    idx = Int(fld(x * si, ONE))
    idx >= gt.n_pts && return g_h
    x_node_l = fld(big(idx) * ONE, si)
    dx_h = x > x_node_l ? x - x_node_l : ZERO_B
    fmax = max(f_h[idx + 1], f_h[idx + 2])
    val = I_h[idx + 1] + mul_up(dx_h, fmax)
    return min(val, g_h)
end

function J_bin_lo(r0::BigInt, r1::BigInt, u_hi::BigInt, C0_hi::BigInt, lam_lo::BigInt, gt::GammaTable)::BigInt
    x0_h = mul_up(mul_up(PI_HI, mul_up(r0, r0)), u_hi)
    x1_l = mul_dn(mul_dn(PI_LO, mul_dn(r1, r1)), u_hi)
    x1_l <= x0_h && return ZERO_B
    d7 = lookup_lo(x1_l, gt.I7_l, gt.f7_l, gt) - lookup_hi(x0_h, gt.I7_h, gt.f7_h, gt.g7_h, gt)
    d9 = lookup_lo(x1_l, gt.I9_l, gt.f9_l, gt) - lookup_hi(x0_h, gt.I9_h, gt.f9_h, gt.g9_h, gt)
    d7 < 0 && (d7 = ZERO_B)
    d9 < 0 && (d9 = ZERO_B)
    inner = d7
    if u_hi > C0_hi
        fac = fld(ONE - fdiv_up(C0_hi, u_hi), 2)
        fac > 0 && (inner += mul_dn(fac, d9))
    end
    inner <= 0 && return ZERO_B
    u2 = mul_up(u_hi, u_hi)
    u72 = mul_up(mul_up(u2, u_hi), sqrt_up(u_hi))
    denom = mul_up(SQRT_PI_HI, u72)
    return fdiv_dn(2 * mul_dn(lam_lo, inner), denom)
end

function exact_int_sin_unit_tri_lo(a_n::Int, b_n::Int, c_n::Int, den::Int)::BigInt
    db = big(den)
    function sc_pi(n::Int)
        n == 0 && return ZERO_B, ZERO_B
        if n > 0
            return fld(big(n) * PI_LO, db), cld(big(n) * PI_HI, db)
        else
            m = big(-n)
            return -cld(m * PI_HI, db), -fld(m * PI_LO, db)
        end
    end
    function sc_sig(n::Int)
        if n >= 0
            lo, hi = sc_pi(n)
            return sin_cos_bounds(lo, hi)
        else
            lo, hi = sc_pi(-n)
            sl, sh, cl, ch = sin_cos_bounds(lo, hi)
            return -sh, -sl, cl, ch
        end
    end
    function div_iv_lo(nl::BigInt, nh::BigInt, dl::BigInt, dh::BigInt)::BigInt
        if dl > 0
            return nl >= 0 ? fdiv_dn(nl, dh) : -fdiv_up(-nl, dl)
        elseif dh < 0
            return (-nh) >= 0 ? fdiv_dn(-nh, -dl) : -fdiv_up(nh, -dh)
        end
        fail("Zero-straddling denominator")
    end
    function mul_iv(xl::BigInt, xh::BigInt, yl::BigInt, yh::BigInt)
        c1 = mul_dn(xl, yl); c2 = mul_dn(xl, yh); c3 = mul_dn(xh, yl); c4 = mul_dn(xh, yh)
        u1 = mul_up(xl, yl); u2 = mul_up(xl, yh); u3 = mul_up(xh, yl); u4 = mul_up(xh, yh)
        return min(c1, c2, c3, c4), max(u1, u2, u3, u4)
    end
    if a_n == 0 && b_n == 0
        sl, _, _, _ = sc_sig(c_n)
        return fld(sl, 2)
    end
    if b_n == 0
        al, ah = sc_pi(a_n)
        scl, sch, ccl, cch = sc_sig(c_n)
        sacl, sach, _, _ = sc_sig(a_n + c_n)
        a2l, a2h = mul_iv(al, ah, al, ah)
        return div_iv_lo(ccl, cch, al, ah) + div_iv_lo(scl - sach, sch - sacl, a2l, a2h)
    end
    if a_n == 0
        bl, bh = sc_pi(b_n)
        scl, sch, ccl, cch = sc_sig(c_n)
        sbcl, sbch, _, _ = sc_sig(b_n + c_n)
        b2l, b2h = mul_iv(bl, bh, bl, bh)
        return div_iv_lo(ccl, cch, bl, bh) + div_iv_lo(scl - sbch, sch - sbcl, b2l, b2h)
    end
    if a_n == b_n
        al, ah = sc_pi(a_n)
        scl, sch, _, _ = sc_sig(c_n)
        sacl, sach, cacl, cach = sc_sig(a_n + c_n)
        a2l, a2h = mul_iv(al, ah, al, ah)
        return div_iv_lo(sacl - sch, sach - scl, a2l, a2h) + div_iv_lo(-cach, -cacl, al, ah)
    end
    al, ah = sc_pi(a_n); bl, bh = sc_pi(b_n)
    abl, abh = mul_iv(al, ah, bl, bh)
    ambl, ambh = sc_pi(a_n - b_n)
    d2l, d2h = mul_iv(ambl, ambh, bl, bh)
    scl, sch, _, _ = sc_sig(c_n)
    sacl, sach, _, _ = sc_sig(a_n + c_n)
    sbcl, sbch, _, _ = sc_sig(b_n + c_n)
    return div_iv_lo(sacl - sch, sach - scl, abl, abh) + div_iv_lo(sbcl - sach, sbch - sacl, d2l, d2h)
end

function E_seg_lb_cell(t_lo::Int, t_hi::Int, den_t::Int, r_lo::BigInt, r_hi::BigInt)::BigInt
    d2 = big(2 * den_t)
    _, h_hi, _, _ = sin_cos_bounds(fld(big(t_hi) * PI_LO, d2), cld(big(t_hi) * PI_HI, d2))
    r_lo <= h_hi && return ZERO_B
    phi_l = acos_lo(fdiv_up(h_hi, r_lo))
    r2_l = mul_dn(r_lo, r_lo)
    h2_l = mul_dn(h_hi, h_hi)
    r2_lu = mul_up(r_lo, r_lo)
    diff_h = r2_lu > h2_l ? r2_lu - h2_l : ZERO_B
    term1_l = mul_dn(fld(r2_l, 2) + h2_l, phi_l)
    term2_h = cld(3 * mul_up(h_hi, sqrt_up(diff_h)), 2)
    num_l = term1_l - term2_h
    num_l <= 0 && return ZERO_B
    h_ll, _, _, c_lu = sin_cos_bounds(fld(big(t_lo) * PI_LO, d2), cld(big(t_lo) * PI_HI, d2))
    rad_h = mul_up(r_hi, r_hi) + ONE - 2 * mul_dn(r_lo, h_ll)
    D_h = sqrt_up(rad_h) + c_lu
    return fdiv_dn(2 * fdiv_dn(num_l, D_h), PI_HI)
end

function area_cls2_C0_ub(rmax_h::BigInt, N_sec::Int)::BigInt
    R_h = ONE + 2 * rmax_h
    s = ZERO_B
    for k in 0:(N_sec - 1)
        th_l = fld(big(k) * PI_LO, big(2 * N_sec))
        sl, _, _, ch = sin_cos_pt(th_l)
        fh = ch + sqrt_up(4 * ONE - mul_dn(sl, sl))
        rh = max(fh, R_h)
        s += mul_up(rh, rh)
    end
    c1 = div_up(s, big(N_sec))
    c2 = fdiv_up(2 * rmax_h + 8 * sqrt_up(ONE + mul_up(rmax_h, rmax_h)), PI_LO) + 4 * ONE
    return min(c1, c2)
end

function area_cls3_C0_ub(t1c::Int, t2c::Int, den_c::Int, dt1::Int, ds::Int,
                         m1_h::BigInt, m2_h::BigInt, m3_h::BigInt, r4_h::BigInt,
                         sectors, N_sec::Int, C0_glob::BigInt)::BigInt
    dth_h = div_up(PI_HI, big(N_sec))
    e2_h = div_up(big(dt1) * PI_HI, big(den_c))
    e3_h = div_up(big(ds) * PI_HI, big(den_c))
    R4_h = ONE + 2 * r4_h
    dc = big(den_c)
    y2_l, y2_h, x2_l, x2_h = sin_cos_bounds(fld(big(den_c - t1c) * PI_LO, dc), cld(big(den_c - t1c) * PI_HI, dc))
    y3_l, y3_h, x3_l, x3_h = sin_cos_bounds(fld(big(2 * den_c - t1c - t2c) * PI_LO, dc), cld(big(2 * den_c - t1c - t2c) * PI_HI, dc))
    r1sq = mul_up(m1_h + dth_h, m1_h + dth_h)
    r2sq = mul_up(m2_h + e2_h + dth_h, m2_h + e2_h + dth_h)
    r3sq = mul_up(m3_h + e3_h + dth_h, m3_h + e3_h + dth_h)
    @inline function dot_hi(cxl, cxh, cyl, cyh, exl, exh, eyl, eyh)
        p1 = max(mul_up(cxl, exl), mul_up(cxl, exh), mul_up(cxh, exl), mul_up(cxh, exh))
        p2 = max(mul_up(cyl, eyl), mul_up(cyl, eyh), mul_up(cyh, eyl), mul_up(cyh, eyh))
        return min(ONE, p1 + p2)
    end
    s = ZERO_B
    for (exl, exh, eyl, eyh) in sectors
        rm = R4_h
        sq1 = mul_up(exh, exh) + r1sq - ONE
        rr1 = exh + (sq1 > 0 ? sqrt_up(sq1) : ZERO_B)
        rr1 > rm && (rm = rr1)
        ce2 = dot_hi(x2_l, x2_h, y2_l, y2_h, exl, exh, eyl, eyh)
        sq2 = mul_up(ce2, ce2) + r2sq - ONE
        rr2 = ce2 + (sq2 > 0 ? sqrt_up(sq2) : ZERO_B)
        rr2 > rm && (rm = rr2)
        ce3 = dot_hi(x3_l, x3_h, y3_l, y3_h, exl, exh, eyl, eyh)
        sq3 = mul_up(ce3, ce3) + r3sq - ONE
        rr3 = ce3 + (sq3 > 0 ? sqrt_up(sq3) : ZERO_B)
        rr3 > rm && (rm = rr3)
        s += mul_up(rm, rm)
    end
    return min(div_up(s, big(N_sec)), C0_glob)
end

function eval_stratum(Eh_h::BigInt, Eh2_h::BigInt, C0_h::BigInt, m_max_h::BigInt, n_max_h::BigInt,
                      kappa_h::BigInt, a_l::BigInt, lam_l::BigInt, kl_l::BigInt,
                      r_edges::Vector{BigInt}, v_mids::Vector{BigInt}, v_his::Vector{BigInt},
                      dvs::Vector{BigInt}, gt::GammaTable)::BigInt
    mp1 = m_max_h + ONE
    rad = mul_dn(mp1, mp1) - kl_l
    rad < 0 && fail("Invalid radical")
    s_cap = max(ZERO_B, mp1 - sqrt_up(rad))
    M_floor = m_max_h - s_cap

    k_over_l = fdiv_up(kappa_h, lam_l)
    Eh_over_l = fdiv_up(Eh_h, lam_l)
    Eh2_over_l2 = fdiv_up(Eh2_h, mul_dn(lam_l, lam_l))

    tot = ZERO_B
    merged = Tuple{BigInt,BigInt,BigInt,Bool,BigInt,BigInt}[]
    km_h = mul_up(kappa_h, m_max_h)
    for ir in 1:(length(r_edges) - 1)
        r0 = r_edges[ir]; r1 = r_edges[ir + 1]
        ar_l = fdiv_dn(a_l, r1)
        t_r = km_h > ar_l ? fdiv_up(km_h - ar_l, lam_l) : ZERO_B
        M_req = max(t_r, n_max_h)
        if M_req <= M_floor
            M_eff = M_floor; d_ext = M_floor - M_req
        else
            M_eff = M_req; d_ext = ZERO_B
        end
        b_h = M_eff + Eh_over_l
        c_h = mul_up(M_eff, M_eff) + 2 * mul_up(M_eff, Eh_over_l) + Eh2_over_l2 + k_over_l
        if d_ext > 0
            tot += mul_dn(d_ext, J_bin_lo(r0, r1, c_h, C0_h, lam_l, gt))
        end
        al0 = mul_dn(PI_LO, mul_dn(r0, r0))
        is_conv = false
        if al0 > 0 && c_h > C0_h
            t_in = 2 * mul_dn(al0, mul_dn(b_h, b_h)) - ONE
            if t_in > 0 && mul_dn(mul_dn(al0, c_h - C0_h), t_in) >= ONE
                is_conv = true
            end
        end
        if !isempty(merged) && merged[end][3] == M_eff && merged[end][4] == is_conv
            p = merged[end]
            merged[end] = (p[1], r1, M_eff, is_conv, b_h, c_h)
        else
            push!(merged, (r0, r1, M_eff, is_conv, b_h, c_h))
        end
    end
    nv = length(dvs)
    for (r0, r1, _, is_conv, b_h, c_h) in merged
        vs = is_conv ? v_mids : v_his
        for iv in 1:nv
            v = vs[iv]
            u_h = mul_up(v, v) + 2 * mul_up(b_h, v) + c_h
            tot += mul_dn(J_bin_lo(r0, r1, u_h, C0_h, lam_l, gt), dvs[iv])
        end
    end
    return tot
end

# Minimal zero-dependency strict JSON parser (rejects floats!)
function parse_json_no_floats(src::AbstractString)
    i = firstindex(src)
    n = lastindex(src)
    skipws() = while i <= n && src[i] in (' ', '\t', '\r', '\n'); i = nextind(src, i); end
    function parse_val()
        skipws()
        i > n && fail("Unexpected EOF")
        c = src[i]
        if c == '"'
            i = nextind(src, i)
            buf = IOBuffer()
            while i <= n && src[i] != '"'
                if src[i] == '\\'
                    i = nextind(src, i)
                    write(buf, src[i])
                else
                    write(buf, src[i])
                end
                i = nextind(src, i)
            end
            i = nextind(src, i)
            return String(take!(buf))
        elseif c == '{'
            i = nextind(src, i); skipws()
            d = Dict{String,Any}()
            if src[i] == '}'; i = nextind(src, i); return d; end
            while true
                k = parse_val()
                skipws(); src[i] == ':' || fail("Expected :"); i = nextind(src, i)
                d[k] = parse_val()
                skipws()
                if src[i] == ','; i = nextind(src, i); continue; end
                src[i] == '}' || fail("Expected }"); i = nextind(src, i); return d
            end
        elseif c == '['
            i = nextind(src, i); skipws()
            arr = Any[]
            if src[i] == ']'; i = nextind(src, i); return arr; end
            while true
                push!(arr, parse_val())
                skipws()
                if src[i] == ','; i = nextind(src, i); continue; end
                src[i] == ']' || fail("Expected ]"); i = nextind(src, i); return arr
            end
        elseif c == 't' && startswith(SubString(src, i), "true")
            i += 4; return true
        elseif c == 'f' && startswith(SubString(src, i), "false")
            i += 5; return false
        elseif c == 'n' && startswith(SubString(src, i), "null")
            i += 4; return nothing
        else
            j = i
            while i <= n && !(src[i] in (' ', '\t', '\r', '\n', ',', '}', ']'))
                i = nextind(src, i)
            end
            tok = SubString(src, j, prevind(src, i))
            (occursin('.', tok) || occursin('e', tok) || occursin('E', tok)) && fail("JSON float rejected: $tok")
            return parse(Int, tok)
        end
    end
    return parse_val()
end

function verify_cert(cert::Dict{String,Any}, gt::Union{Nothing,GammaTable}=nothing; verbose::Bool=true)
    get(cert, "schema_version", "") == "c12a_lb_cert_v1" || fail("Bad schema_version")
    p = cert["parameters"]
    kl_q = parse_rat(p["kappa_lo"]); kh_q = parse_rat(p["kappa_hi"])
    al_q = parse_rat(p["a_lo"]); ah_q = parse_rat(p["a_hi"])
    B5_q = parse_rat(p["B5_kc2026"])

    (kl_q <= 54//100 && 54//100 <= kh_q) || fail("kappa miss 0.54")
    (al_q <= 8//100 && 8//100 <= ah_q) || fail("a miss 0.08")
    B5_q <= big(66562728386664149) // big(10)^17 || fail("B5 exceeds [KC2026]")
    (1//2 < kl_q && kh_q < 2//3) || fail("kappa outside (1/2, 2/3)")

    kappa_l = frac_lo(kl_q); kappa_h = frac_up(kh_q)
    a_l = frac_lo(al_q); lam_l = ONE - kappa_h
    kl_l = fdiv_dn(kappa_l, ONE - kappa_l)
    B5_l = frac_lo(B5_q)

    g = cert["grid"]
    nr2 = Int(g["nr2"]); nsub = Int(g["nsub"]); nr3 = Int(g["nr3"])
    N_sec2 = Int(g["N_sec2"]); N_sec3 = Int(g["N_sec3"])
    M_K = Int(g["M_series_K"]); G_K = Int(g["gamma_series_K"])
    G_xmax = Int(g["gamma_table_xmax"]); G_step = Int(g["gamma_table_step_inv"])

    r_edges = [frac_lo(parse_rat(s)) for s in g["r_edges"]]
    v_edges = [frac_lo(parse_rat(s)) for s in g["v_edges"]]
    r_edges[1] == 0 || fail("r_edges[1] != 0")
    v_edges[1] == 0 || fail("v_edges[1] != 0")
    for k in 1:(length(r_edges)-1); r_edges[k] < r_edges[k+1] || fail("r_edges not increasing"); end
    for k in 1:(length(v_edges)-1); v_edges[k] < v_edges[k+1] || fail("v_edges not increasing"); end
    v_mids = [cld(v_edges[k] + v_edges[k+1], 2) for k in 1:(length(v_edges)-1)]
    v_his = v_edges[2:end]
    dvs = [v_edges[k+1] - v_edges[k] for k in 1:(length(v_edges)-1)]

    gt === nothing && (gt = build_gamma_table(G_xmax, G_step, G_K))
    c2 = build_M_coeffs(M_K)

    # Class 2
    r2_l = [sqrt_dn(fdiv_dn(big(k) * ONE, big(nr2) * ONE)) for k in 0:nr2]
    r2_h = [sqrt_up(fdiv_up(big(k) * ONE, big(nr2) * ONE)) for k in 0:nr2]
    r2_h[nr2 + 1] = ONE
    M2_l = [M_series_bounds(r2_l[k+1], r2_l[k+1], c2, M_K)[1] for k in 0:nr2]
    M2_h = [M_series_bounds(r2_h[k+1], r2_h[k+1], c2, M_K)[2] for k in 0:nr2]
    C0_2 = [area_cls2_C0_ub(r2_h[k+1], N_sec2) for k in 0:nr2]

    sum2 = ZERO_B
    for i3 in 0:(nr2 - 1), i4 in i3:(nr2 - 1)
        mult = i3 == i4 ? 1 : 2
        r3h = r2_h[i3 + 2]; r4h = r2_h[i4 + 2]
        M3l = M2_l[i3 + 1]; M3h = M2_h[i3 + 2]
        M4l = M2_l[i4 + 1]; M4h = M2_h[i4 + 2]
        rat = min(ONE, fdiv_up(r3h, r4h))
        _, Mrat = M_series_bounds(rat, rat, c2, M_K)
        N34 = mul_up(r4h, Mrat)
        P_l = ONE + M3l + M4l + max(M3l, M4l)
        S_h = 2 * ONE + 2 * M3h + 2 * M4h + N34
        Eh_h = fdiv_up(mul_up(kappa_h, S_h) - fld(mul_dn(3 * kappa_l - ONE, P_l), 2), PI_LO)
        g_pos = fld(mul_dn(kappa_l + 3 * ONE, P_l), 2)
        Eg_l = g_pos > S_h ? fdiv_dn(g_pos - S_h, PI_HI) : ZERO_B
        Eh2_h = max(ZERO_B, div_up(mul_up(ONE + mul_up(kappa_h, kappa_h), 2 * ONE + mul_up(r3h, r3h) + mul_up(r4h, r4h)), big(4)) - mul_dn(Eg_l, Eg_l))
        sum2 += mult * eval_stratum(Eh_h, Eh2_h, C0_2[i4 + 2], 2 * ONE, ONE + r4h,
                                    kappa_h, a_l, lam_l, kl_l, r_edges, v_mids, v_his, dvs, gt)
    end
    cls2_l = fld(sum2, big(nr2 * nr2))

    # Class 3
    den_t = 6 * nsub
    jac_l = fld(12 * PI_LO, big(den_t * den_t))
    r3_l = [sqrt_dn(fdiv_dn(big(k) * ONE, big(nr3) * ONE)) for k in 0:nr3]
    r3_h = [sqrt_up(fdiv_up(big(k) * ONE, big(nr3) * ONE)) for k in 0:nr3]
    r3_h[nr3 + 1] = ONE
    M3_h = [M_series_bounds(r3_h[k+1], r3_h[k+1], c2, M_K)[2] for k in 0:nr3]
    sectors3 = [begin
        al = fld(big(2 * k + 1) * PI_LO, big(N_sec3))
        ah = cld(big(2 * k + 1) * PI_HI, big(N_sec3))
        syl, syh, cxl, cxh = sin_cos_bounds(al, ah)
        (cxl, cxh, syl, syh)
    end for k in 0:(N_sec3 - 1)]
    C0_glob = fdiv_up(2 * ONE + 8 * sqrt_up(2 * ONE), PI_LO) + 4 * ONE
    ts3 = 3 * sqrt_up(3 * ONE)

    tris = Tuple{Tuple{Int,Int},Tuple{Int,Int},Tuple{Int,Int}}[]
    for i in 0:(nsub - 1), j in 0:(nsub - i - 1)
        p00 = (2 * j, 3 * i + 2 * j)
        p10 = (2 * j, 3 * (i + 1) + 2 * j)
        p01 = (2 * (j + 1), 3 * i + 2 * (j + 1))
        push!(tris, (p00, p10, p01))
        if i + j + 1 < nsub
            p11 = (2 * (j + 1), 3 * (i + 1) + 2 * (j + 1))
            push!(tris, (p10, p11, p01))
        end
    end

    cls3_l = ZERO_B; wt3_sum = ZERO_B
    d2t = big(2 * den_t)
    for (v0, v1, v2) in tris
        s_l = ZERO_B
        for (c1, c2c) in ((1, 0), (0, 1), (1, 1))
            s_l += exact_int_sin_unit_tri_lo(
                c1 * (v1[1] - v0[1]) + c2c * (v1[2] - v0[2]),
                c1 * (v2[1] - v0[1]) + c2c * (v2[2] - v0[2]),
                c1 * v0[1] + c2c * v0[2], den_t)
        end
        s_l <= 0 && fail("Non-positive triangle weight")
        wt_l = mul_dn(jac_l, s_l)
        wt3_sum += wt_l

        t1l = min(v0[1], v1[1], v2[1]); t1h = max(v0[1], v1[1], v2[1])
        t2l = min(v0[2], v1[2], v2[2]); t2h = max(v0[2], v1[2], v2[2])
        t3l = min(den_t - v0[1] - v0[2], den_t - v1[1] - v1[2], den_t - v2[1] - v2[2])
        t3h = max(den_t - v0[1] - v0[2], den_t - v1[1] - v1[2], den_t - v2[1] - v2[2])
        den_c = 3 * den_t
        t1c = v0[1] + v1[1] + v2[1]; t2c = v0[2] + v1[2] + v2[2]
        dt1 = max(abs(3 * v0[1] - t1c), abs(3 * v1[1] - t1c), abs(3 * v2[1] - t1c))
        ds = max(abs(3 * (v0[1] + v0[2]) - (t1c + t2c)),
                 abs(3 * (v1[1] + v1[2]) - (t1c + t2c)),
                 abs(3 * (v2[1] + v2[2]) - (t1c + t2c)))

        cos_h(tn) = sin_cos_bounds(fld(big(tn) * PI_LO, d2t), cld(big(tn) * PI_HI, d2t))[4]
        function p3v(v)
            c1l = sin_cos_bounds(fld(big(v[1]) * PI_LO, d2t), cld(big(v[1]) * PI_HI, d2t))[3]
            c2l = sin_cos_bounds(fld(big(v[2]) * PI_LO, d2t), cld(big(v[2]) * PI_HI, d2t))[3]
            ssl = sin_cos_bounds(fld(big(v[1] + v[2]) * PI_LO, d2t), cld(big(v[1] + v[2]) * PI_HI, d2t))[1]
            return 2 * (c1l + c2l + ssl)
        end
        L1h = 2 * cos_h(t1l); L2h = 2 * cos_h(t2l); L3h = 2 * cos_h(t3l)
        P3l = min(p3v(v0), p3v(v1), p3v(v2))
        P3h = min(ts3, L1h + L2h + L3h)

        tri_sum = ZERO_B
        for i4 in 0:(nr3 - 1)
            r4l = r3_l[i4 + 1]; r4h = r3_h[i4 + 2]; M4h = M3_h[i4 + 2]
            dP = (E_seg_lb_cell(t1l, t1h, den_t, r4l, r4h)
                  + E_seg_lb_cell(t2l, t2h, den_t, r4l, r4h)
                  + E_seg_lb_cell(t3l, t3h, den_t, r4l, r4h))
            Eh_h = fdiv_up(cld(mul_up(ONE - kappa_l, P3h), 2) - fld(mul_dn(3 * kappa_l - ONE, dP), 2) + 3 * mul_up(kappa_h, M4h), PI_LO)
            g_pos = fld(mul_dn(kappa_l + ONE, P3l), 2) + fld(mul_dn(kappa_l + 3 * ONE, dP), 2)
            Eg_l = g_pos > 3 * M4h ? fdiv_dn(g_pos - 3 * M4h, PI_HI) : ZERO_B
            Eh2_h = max(ZERO_B, div_up(mul_up(ONE + mul_up(kappa_h, kappa_h), 3 * ONE + mul_up(r4h, r4h)), big(4)) - mul_dn(Eg_l, Eg_l))
            opr4 = ONE + r4h
            m1h = max(L1h, L3h, opr4); m2h = max(L1h, L2h, opr4); m3h = max(L2h, L3h, opr4)
            mmax = max(m1h, m2h, m3h, opr4); nmax = max(L2h, opr4)
            C0h = area_cls3_C0_ub(t1c, t2c, den_c, dt1, ds, m1h, m2h, m3h, r4h, sectors3, N_sec3, C0_glob)
            tri_sum += eval_stratum(Eh_h, Eh2_h, C0h, mmax, nmax, kappa_h, a_l, lam_l, kl_l, r_edges, v_mids, v_his, dvs, gt)
        end
        cls3_l += mul_dn(wt_l, fld(tri_sum, big(nr3)))
    end
    wt3_sum <= ONE || fail("wt3_sum > 1")

    added_l = fld(cls2_l + cls3_l, 2)
    total_l = B5_l + added_l

    cl = cert["claimed_bounds"]
    cls2_l >= frac_up(parse_rat(cl["class2_lb"])) || fail("class2_lb failed")
    cls3_l >= frac_up(parse_rat(cl["class3_lb"])) || fail("class3_lb failed")
    added_l >= frac_up(parse_rat(cl["added_lb"])) || fail("added_lb failed")
    total_l >= frac_up(parse_rat(cl["total_lb"])) || fail("total_lb failed")
    total_l > frac_up(parse_rat(cl["headline_lb"])) || fail("headline_lb failed")
    frac_up(parse_rat(cl["headline_lb"])) > frac_up(parse_rat(cl["prior_teorth_wr_gu2026"])) || fail("no beat over prior WR")

    if verbose
        println("  Class 2 certified LB  = ", fmt_dec(cls2_l, 12))
        println("  Class 3 certified LB  = ", fmt_dec(cls3_l, 12), " (wt sum = ", fmt_dec(wt3_sum, 12), ")")
        println("  Added 4-pt surplus LB = ", fmt_dec(added_l, 12))
        println("  TOTAL beta_2 LB       = ", fmt_dec(total_l, 12), " > ", cl["headline_lb"])
    end
    return (cls2_l=cls2_l, cls3_l=cls3_l, added_l=added_l, total_l=total_l, gt=gt)
end

function run_gu_calibration(p, gt::GammaTable)
    kappa_h = frac_up(parse_rat(p["kappa_hi"]))
    lam_l = ONE - kappa_h
    B5_l = frac_lo(parse_rat(p["B5_kc2026"]))
    C0 = frac_up(big(33) // big(4))
    r0 = frac_lo(big(49) // big(100))
    r1 = frac_lo(big(317) // big(1000))
    rs = frac_lo(big(19) // big(100))
    ve = [frac_lo(big(i) // big(5)) for i in 0:40]
    vm = [cld(ve[i] + ve[i+1], 2) for i in 1:40]
    vh = ve[2:end]
    dv = [ve[i+1] - ve[i] for i in 1:40]
    tot = ZERO_B
    for (bk, ck) in ((frac_up(big(3836)//1000), frac_up(big(1705)//100)),
                     (frac_up(big(4055)//1000), frac_up(big(1867)//100)))
        sk = ZERO_B
        for iv in 1:40
            v = vh[iv]; u = mul_up(v, v) + 2 * mul_up(bk, v) + ck
            sk += mul_dn(J_bin_lo(ZERO_B, rs, u, C0, lam_l, gt), dv[iv])
        end
        for iv in 1:40
            v = vm[iv]; u = mul_up(v, v) + 2 * mul_up(bk, v) + ck
            sk += mul_dn(J_bin_lo(rs, r0, u, C0, lam_l, gt), dv[iv])
        end
        tot += fld(sk, 2)
    end
    tot += mul_dn(frac_lo(big(16)//100), J_bin_lo(ZERO_B, r1, 21 * ONE, C0, lam_l, gt))
    return B5_l + tot
end

function run_negative_controls(cert, gt)
    function expect_fail(name, f)
        ok = false
        try
            f()
        catch
            ok = true
        end
        ok || fail("Negative control $name was NOT rejected!")
    end
    expect_fail("j1_json_float", () -> parse_json_no_floats("{\"x\": 0.5}"))
    c2 = deepcopy(cert); c2["parameters"]["B5_kc2026"] = "66562728386664150/100000000000000000"
    expect_fail("j2_inflated_B5", () -> verify_cert(c2, gt; verbose=false))
    c3 = deepcopy(cert); c3["parameters"]["kappa_lo"] = "54001/100000"; c3["parameters"]["kappa_hi"] = "54002/100000"
    expect_fail("j3_kappa_miss", () -> verify_cert(c3, gt; verbose=false))
    c4 = deepcopy(cert); c4["grid"]["r_edges"][2], c4["grid"]["r_edges"][3] = c4["grid"]["r_edges"][3], c4["grid"]["r_edges"][2]
    expect_fail("j4_bad_r_edges", () -> verify_cert(c4, gt; verbose=false))
    c5 = deepcopy(cert); c5["claimed_bounds"]["total_lb"] = "666/1000"
    expect_fail("j5_overclaim_total", () -> verify_cert(c5, gt; verbose=false))
    c6 = deepcopy(cert); c6["claimed_bounds"]["headline_lb"] = c6["claimed_bounds"]["prior_teorth_wr_gu2026"]
    expect_fail("j6_non_strict_beat", () -> verify_cert(c6, gt; verbose=false))
    return 6
end

function main()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c12a_lb_cert.json")
    println("=== Independent Julia Engine 2 Verifier (Decimal 10^36) for C_12a LB (WR #48) ===")
    src = read(cert_path, String)
    cert = parse_json_no_floats(src)
    println("[1/4] Strict zero-float JSON parse PASS.")
    g = cert["grid"]
    gt = build_gamma_table(Int(g["gamma_table_xmax"]), Int(g["gamma_table_step_inv"]), Int(g["gamma_series_K"]))
    gu_lb = run_gu_calibration(cert["parameters"], gt)
    gu_lb > frac_up(big(66575)//100000) || fail("Gu calibration failed")
    println("[2/4] Calibration PASS: [Gu2026] reproduced at ", fmt_dec(gu_lb, 12), " > 0.66575.")
    println("[3/4] Verifying C_12a LB certificate:")
    res = verify_cert(cert, gt; verbose=true)
    res.total_l > gu_lb || fail("Did not strictly beat Gu calibration")
    nneg = run_negative_controls(cert, gt)
    println("[4/4] Negative controls PASS: $nneg/$nneg rejected.")
    println("ALL JULIA ENGINE 2 CHECKS PASSED.")
end

main()
