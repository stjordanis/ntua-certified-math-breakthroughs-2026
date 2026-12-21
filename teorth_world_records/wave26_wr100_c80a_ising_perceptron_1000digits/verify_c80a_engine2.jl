#=
Independent Engine 2 Zero-Float Verifier for C_80a (1,000 Certified Decimal Digits BOTH SIDES)
==============================================================================================
Ising Perceptron Capacity Threshold ([KM1989], [H2024], [DS2025], [Shm2026], [NW2026-80a], [Tir2026-80a-v2]):
  C_80a := inf { alpha > 0 : P(Z(G) > 0) -> 0 as N -> inf } for M = floor(alpha * N).

Standalone Julia 1.12.7 + Arblib.jl verifier for `cert_c80a.json` (zero code shared with Engine 1!).

Strict Certification Guarantees:
  1. Zero IEEE-754 Float64/Float32 literals or conversions in any mathematical bound or
     verification step (only Arb / BigInt / Int64).
  2. Zero `@assert` macros used for proof obligations (explicit `if !...; error(...); end`).
  3. Strict zero-float JSON parser rejecting any JSON float literal immediately.
  4. ZERO black-box numerical integrators! Independently verifies all 5 proof pillars:
     exact dual-sided live dominance (+940d UB, +900d LB), Maclaurin erfc cross-check +
     closed-form analytic-strip aliasing & tail bounds, box derivative contraction & 535-dps
     IVT fixed points + exact quadratic Envelope Theorem error bounds, 1,045-dps free-entropy
     sign certification G(alpha_lo, q_L) > 0 > G(alpha_hi, q_U), and global monotonicity.
  5. Executes 10 planted adversarial negative controls proving corrupted certificates are REJECTED.
=#

using Arblib
using SHA

const NW2026_UB_NUM = parse(BigInt, "833078599739579233689086893266965908052132750262664499512116")
const NW2026_UB_EXP = 60
const TIR2026_V2_LB_NUM = parse(BigInt, "8330785997395792336890868932669659080521327502626644995121153545894613629680905334138135980275498722")
const TIR2026_V2_LB_EXP = 100

function parse_strict_json(src::String)
    bytes = codeunits(src)
    n = length(bytes)
    pos = Ref(1)

    function skip_ws()
        while pos[] <= n && (bytes[pos[]] == 0x20 || bytes[pos[]] == 0x09 || bytes[pos[]] == 0x0a || bytes[pos[]] == 0x0d)
            pos[] += 1
        end
    end

    function parse_str()::String
        if pos[] > n || bytes[pos[]] != 0x22; error("Expected string quote"); end
        pos[] += 1
        buf = IOBuffer()
        while pos[] <= n
            b = bytes[pos[]]
            if b == 0x22
                pos[] += 1
                return String(take!(buf))
            elseif b == 0x5c
                pos[] += 1
                if pos[] > n; error("Unterminated escape"); end
                esc = bytes[pos[]]
                if esc == 0x22 || esc == 0x5c || esc == 0x2f; write(buf, esc)
                elseif esc == 0x6e; write(buf, 0x0a)
                elseif esc == 0x72; write(buf, 0x0d)
                elseif esc == 0x74; write(buf, 0x09)
                else; error("Unsupported JSON escape"); end
                pos[] += 1
            else
                write(buf, b)
                pos[] += 1
            end
        end
        error("Unterminated string")
    end

    function parse_val()
        skip_ws()
        if pos[] > n; error("Unexpected EOF"); end
        b = bytes[pos[]]
        if b == 0x7b
            pos[] += 1
            d = Dict{String, Any}()
            skip_ws()
            if pos[] <= n && bytes[pos[]] == 0x7d; pos[] += 1; return d; end
            while true
                skip_ws(); k = parse_str(); skip_ws()
                if pos[] > n || bytes[pos[]] != 0x3a; error("Expected ':'"); end
                pos[] += 1
                d[k] = parse_val()
                skip_ws()
                if pos[] <= n && bytes[pos[]] == 0x2c; pos[] += 1
                elseif pos[] <= n && bytes[pos[]] == 0x7d; pos[] += 1; return d
                else; error("Expected ',' or '}'"); end
            end
        elseif b == 0x5b
            pos[] += 1
            arr = Any[]
            skip_ws()
            if pos[] <= n && bytes[pos[]] == 0x5d; pos[] += 1; return arr; end
            while true
                push!(arr, parse_val())
                skip_ws()
                if pos[] <= n && bytes[pos[]] == 0x2c; pos[] += 1
                elseif pos[] <= n && bytes[pos[]] == 0x5d; pos[] += 1; return arr
                else; error("Expected ',' or ']'"); end
            end
        elseif b == 0x22
            return parse_str()
        elseif b == 0x74
            if pos[] + 3 <= n && String(bytes[pos[]:(pos[] + 3)]) == "true"; pos[] += 4; return true; end
            error("Invalid literal")
        elseif b == 0x66
            if pos[] + 4 <= n && String(bytes[pos[]:(pos[] + 4)]) == "false"; pos[] += 5; return false; end
            error("Invalid literal")
        elseif b == 0x2d || (b >= 0x30 && b <= 0x39)
            start = pos[]
            if b == 0x2d; pos[] += 1; end
            while pos[] <= n && (bytes[pos[]] >= 0x30 && bytes[pos[]] <= 0x39); pos[] += 1; end
            if pos[] <= n && (bytes[pos[]] == 0x2e || bytes[pos[]] == 0x65 || bytes[pos[]] == 0x45)
                error("JSON float literal rejected at byte $(pos[])")
            end
            return parse(BigInt, String(bytes[start:(pos[] - 1)]))
        else
            error("Unexpected JSON token at byte $(pos[])")
        end
    end

    val = parse_val()
    skip_ws()
    if pos[] <= n; error("Trailing bytes after JSON"); end
    return val
end

function reject_json_floats(obj, path::String="root")
    if obj isa AbstractFloat
        error("JSON float detected at $path")
    elseif obj isa AbstractDict
        for (k, v) in obj; reject_json_floats(v, "$path.$k"); end
    elseif obj isa AbstractVector
        for (i, v) in enumerate(obj); reject_json_floats(v, "$path[$i]"); end
    end
end

function parse_exact_bigint(val, name::String)::BigInt
    if val isa Bool; error("$name must not be Bool")
    elseif val isa Integer; return BigInt(val)
    elseif val isa AbstractString
        s = strip(String(val))
        if isempty(s); error("$name is empty"); end
        si = startswith(s, "-") ? 2 : 1
        if si > lastindex(s); error("$name invalid integer"); end
        for ch in s[si:end]
            if !isdigit(ch); error("$name invalid integer"); end
        end
        return parse(BigInt, s)
    else
        error("$name invalid type $(typeof(val))")
    end
end

dps_to_bits(dps::Int)::Int = ((dps * 3322) ÷ 1000) + 64
fmt_arb(x::Arb)::String = string(Arb(x, prec=48))

function arb_pi(prec::Int)::Arb
    p = Arb(prec=prec)
    Arblib.const_pi!(p)
    return p
end

function arb_erfc(x::Arb, prec::Int)::Arb
    y = Arb(prec=prec)
    Arblib.hypgeom_erfc!(y, x)
    return y
end

function arb_hull(a::Arb, b::Arb, prec::Int)::Arb
    lo = min(Arblib.lbound(Arb, a), Arblib.lbound(Arb, b))
    hi = max(Arblib.ubound(Arb, a), Arblib.ubound(Arb, b))
    return Arb((lo, hi), prec=prec)
end

function add_sym_err(x::Arb, err::Arb, prec::Int)::Arb
    e = Arb(Arblib.ubound(Arb, abs(err)), prec=prec)
    return x + Arb((-e, e), prec=prec)
end

function crosscheck_erfc_series()
    prec = dps_to_bits(90)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    pi_a = arb_pi(prec)
    two_inv_rtpi = two_a / sqrt(pi_a)
    tol = one_a / Arb(BigInt(10)^75, prec=prec)
    tests = ((1, 4), (1, 2), (1, 1), (2, 1), (3, 1))
    for (num, den) in tests
        u = Arb(num, prec=prec) / Arb(den, prec=prec)
        u2 = u * u
        s = Arb(0, prec=prec)
        term = u
        K = 140
        for k in 0:(K - 1)
            val = term / Arb(2 * k + 1, prec=prec)
            s = iseven(k) ? (s + val) : (s - val)
            term = term * u2 / Arb(k + 1, prec=prec)
        end
        rem = Arblib.ubound(Arb, abs(term) / Arb(2 * K + 1, prec=prec))
        erfc_ser = one_a - two_inv_rtpi * add_sym_err(s, rem, prec)
        erfc_lib = arb_erfc(u, prec)
        if !Arblib.overlaps(erfc_ser, erfc_lib)
            error("Pillar 1a failed: erfc Maclaurin cross-check mismatch at $num/$den")
        end
        if !(abs(erfc_ser - erfc_lib) < tol)
            error("Pillar 1a failed: erfc Maclaurin precision loss at $num/$den")
        end
    end
end

function strip_error_I1_I2(c::Arb, eta1::Arb, h1_inv::Int, R::Int)
    prec = dps_to_bits(100)
    zero_a = Arb(0, prec=prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    three_a = Arb(3, prec=prec)
    four_a = Arb(4, prec=prec)
    pi_a = arb_pi(prec)
    rt2 = sqrt(two_a)
    inv_rt2pi = one_a / sqrt(two_a * pi_a)
    c_u = Arb(Arblib.ubound(Arb, c), prec=prec)
    c_l = Arb(Arblib.lbound(Arb, c), prec=prec)
    eta1_a = Arb(eta1, prec=prec)
    R_a = Arb(R, prec=prec)

    if !(c_l > zero_a && eta1_a > zero_a && R >= 4)
        error("Pillar 1b failed: invalid (c, eta1, R)")
    end

    delta = c_u * eta1_a / rt2
    one_m_d2 = one_a - delta * delta
    e_d2 = exp(delta * delta)
    two_m_ed2 = two_a - e_d2
    if !(one_m_d2 > zero_a && two_m_ed2 > zero_a)
        error("Pillar 1b failed: analytic-strip condition 1-delta^2 > 0 & 2-exp(delta^2) > 0 violated")
    end

    e_eta1 = exp(eta1_a * eta1_a / two_a)
    m1_neg = (two_a / (one_m_d2 * one_m_d2)) * (c_u * c_u / four_a + c_u / sqrt(pi_a) + one_a / two_a)
    m1_pos = (e_d2 * e_d2) / (pi_a * two_m_ed2 * two_m_ed2)
    M1 = e_eta1 * (m1_neg + m1_pos)

    m2_neg = (
        one_a / two_a * (log(two_a * sqrt(pi_a) / one_m_d2) + delta * delta + pi_a / two_a)
        + c_u / (two_a * sqrt(pi_a))
        + c_u * c_u / four_a
    )
    m2_pos = one_a / two_a * (log(two_a / two_m_ed2) + pi_a / two_a)
    M2 = e_eta1 * (m2_neg + m2_pos)

    denom_alias = exp(two_a * pi_a * eta1_a * Arb(h1_inv, prec=prec)) - one_a
    if !(denom_alias > zero_a); error("Pillar 1b failed: invalid aliasing denominator"); end
    alias1 = two_a * M1 / denom_alias
    alias2 = two_a * M2 / denom_alias

    eR = exp(-R_a * R_a / two_a)
    tail1 = two_a * eR * inv_rt2pi * (c_u * c_u * (R_a + one_a / R_a) + two_a * rt2 * c_u + three_a / R_a)
    tail2 = two_a * eR * inv_rt2pi * (
        c_u * c_u * (R_a + one_a / R_a) / two_a
        + c_u / rt2
        + (log(two_a * sqrt(pi_a)) + one_a) / R_a
    )

    err1 = Arblib.ubound(Arb, alias1 + tail1)
    err2 = Arblib.ubound(Arb, alias2 + tail2)
    return err1, err2, delta, two_m_ed2
end

function strip_error_I3_I4(s::Arb, eta2::Arb, h2_inv::Int, R::Int)
    prec = dps_to_bits(100)
    zero_a = Arb(0, prec=prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    four_a = Arb(4, prec=prec)
    pi_a = arb_pi(prec)
    inv_rt2pi = one_a / sqrt(two_a * pi_a)
    s_u = Arb(Arblib.ubound(Arb, s), prec=prec)
    s_l = Arb(Arblib.lbound(Arb, s), prec=prec)
    eta2_a = Arb(eta2, prec=prec)
    R_a = Arb(R, prec=prec)

    if !(s_l > zero_a && eta2_a > zero_a && R >= 4)
        error("Pillar 1c failed: invalid (s, eta2, R)")
    end

    b = s_u * eta2_a
    cb = cos(b)
    if !(b < pi_a / two_a && cb > zero_a)
        error("Pillar 1c failed: analytic-strip condition s*eta2 < pi/2 & cos(s*eta2) > 0 violated")
    end

    e_eta2 = exp(eta2_a * eta2_a / two_a)
    M3 = e_eta2 / (cb * cb)
    M4 = e_eta2 * (s_u * sqrt(two_a / pi_a) + log(one_a / cb) + pi_a / two_a)

    denom_alias = exp(two_a * pi_a * eta2_a * Arb(h2_inv, prec=prec)) - one_a
    if !(denom_alias > zero_a); error("Pillar 1c failed: invalid aliasing denominator"); end
    alias3 = two_a * M3 / denom_alias
    alias4 = two_a * M4 / denom_alias

    eR = exp(-R_a * R_a / two_a)
    tail3 = four_a * eR * inv_rt2pi / R_a
    tail4 = four_a * s_u * eR * inv_rt2pi

    err3 = Arblib.ubound(Arb, alias3 + tail3)
    err4 = Arblib.ubound(Arb, alias4 + tail4)
    return err3, err4, b, cb
end

function strip_error_derivs(c::Arb, s::Arb, eta1::Arb, eta2::Arb, h1_inv::Int, h2_inv::Int, R::Int)
    prec = dps_to_bits(100)
    zero_a = Arb(0, prec=prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    three_a = Arb(3, prec=prec)
    pi_a = arb_pi(prec)
    rt2 = sqrt(two_a)
    inv_rt2pi = one_a / sqrt(two_a * pi_a)
    c_u = Arb(Arblib.ubound(Arb, c), prec=prec)
    s_u = Arb(Arblib.ubound(Arb, s), prec=prec)
    eta1_a = Arb(eta1, prec=prec)
    eta2_a = Arb(eta2, prec=prec)
    R_a = Arb(R, prec=prec)

    delta = c_u * eta1_a / rt2
    one_m_d2 = one_a - delta * delta
    e_d2 = exp(delta * delta)
    two_m_ed2 = two_a - e_d2
    if !(one_m_d2 > zero_a && two_m_ed2 > zero_a)
        error("Pillar 2a failed: strip condition violated for I1'(c)")
    end

    m0 = one_a / two_a
    m1 = inv_rt2pi
    m2 = one_a / two_a
    m3 = sqrt(two_a / pi_a)
    m4 = three_a / two_a

    A = c_u / one_m_d2
    B = rt2 / one_m_d2
    C = A + c_u
    D = B + c_u * eta1_a
    q2 = C
    q1 = D + C * eta1_a
    q0 = D * eta1_a
    p4 = two_a * A * A * q2
    p3 = two_a * (A * A * q1 + two_a * A * B * q2)
    p2 = two_a * (A * A * q0 + two_a * A * B * q1 + B * B * q2)
    p1 = two_a * (two_a * A * B * q0 + B * B * q1)
    p0 = two_a * B * B * q0
    M5_neg = p4 * m4 + p3 * m3 + p2 * m2 + p1 * m1 + p0 * m0

    Rplus = sqrt(two_a / pi_a) * e_d2 / two_m_ed2
    M5_pos = two_a * Rplus * Rplus * (
        c_u * m2 + (two_a * c_u * eta1_a + Rplus) * m1 + eta1_a * (c_u * eta1_a + Rplus) * m0
    )
    M5 = exp(eta1_a * eta1_a / two_a) * (M5_neg + M5_pos)
    alias5 = two_a * M5 / (exp(two_a * pi_a * eta1_a * Arb(h1_inv, prec=prec)) - one_a)

    eR = exp(-R_a * R_a / two_a)
    t1 = one_a
    t2 = R_a + one_a / R_a
    t3 = R_a * R_a + two_a
    t4 = R_a * R_a * R_a + three_a * R_a + three_a / R_a
    tail5 = two_a * eR * inv_rt2pi * (
        Arb(4, prec=prec) * (c_u^3) * t4
        + Arb(12, prec=prec) * rt2 * c_u * c_u * t3
        + Arb(26, prec=prec) * c_u * t2
        + (Arb(8, prec=prec) * rt2 + two_a) * t1
    )
    err5 = Arblib.ubound(Arb, alias5 + tail5)

    b = s_u * eta2_a
    cb = cos(b)
    if !(b < pi_a / two_a && cb > zero_a)
        error("Pillar 2a failed: strip condition violated for dPsi/dqhat")
    end
    M6 = exp(eta2_a * eta2_a / two_a) * (one_a + three_a / (cb * cb)) / (cb * cb)
    alias6 = two_a * M6 / (exp(two_a * pi_a * eta2_a * Arb(h2_inv, prec=prec)) - one_a)
    tail6 = Arb(8, prec=prec) * eR * inv_rt2pi / R_a
    err6 = Arblib.ubound(Arb, alias6 + tail6)
    return err5, err6
end

function eval_I1_I2_rigorous(c::Arb, eta1::Arb, h1_inv::Int, R::Int, work_dps::Int; blk::Int=256)
    err1, err2, delta, two_m_ed2 = strip_error_I1_I2(c, eta1, h1_inv, R)
    prec = dps_to_bits(work_dps)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    pi_a = arb_pi(prec)
    rt2 = sqrt(two_a)
    inv_rt2pi = one_a / sqrt(two_a * pi_a)
    h1 = one_a / Arb(h1_inv, prec=prec)
    N1 = R * h1_inv

    s_qhat = two_a / pi_a
    s_logphi = -log(two_a)

    for b_start in 1:blk:N1
        b_end = min(N1, b_start + blk - 1)
        drop = (215 * Int64(b_start) * Int64(b_start)) ÷ (1000 * Int64(h1_inv) * Int64(h1_inv))
        dps_b = max(45, work_dps - Int(drop))
        pb = dps_to_bits(dps_b)
        c_b = Arb(c, prec=pb)
        h1_b = Arb(h1, prec=pb)
        rt2_b = Arb(rt2, prec=pb)
        inv_b = Arb(inv_rt2pi, prec=pb)
        one_b = Arb(1, prec=pb)
        two_b = Arb(2, prec=pb)
        z0 = Arb(b_start, prec=pb) * h1_b
        gauss = exp(-z0 * z0 / two_b)
        g_step = exp(-h1_b * h1_b)
        g_ratio = exp(-(two_b * z0 + h1_b) * h1_b / two_b)
        u_step = c_b * h1_b / rt2_b
        u = Arb(b_start, prec=pb) * u_step
        phi_val = exp(-u * u) * inv_b
        p_step = exp(-two_b * u_step * u_step)
        p_ratio = exp(-(two_b * u + u_step) * u_step)
        loc_q = Arb(0, prec=pb)
        loc_l = Arb(0, prec=pb)
        erfc_buf = Arb(prec=pb)
        for _ in b_start:b_end
            Arblib.hypgeom_erfc!(erfc_buf, u)
            phi_neg = erfc_buf / two_b
            phi_pos = one_b - phi_neg
            r_neg = phi_val / phi_neg
            r_pos = phi_val / phi_pos
            loc_q = loc_q + gauss * (r_neg * r_neg + r_pos * r_pos)
            loc_l = loc_l + gauss * (log(phi_neg) + log(phi_pos))
            gauss = gauss * g_ratio
            g_ratio = g_ratio * g_step
            phi_val = phi_val * p_ratio
            p_ratio = p_ratio * p_step
            u = u + u_step
        end
        s_qhat = s_qhat + Arb(loc_q, prec=prec)
        s_logphi = s_logphi + Arb(loc_l, prec=prec)
    end

    I1 = add_sym_err(s_qhat * h1 * inv_rt2pi, err1, prec)
    I2 = add_sym_err(s_logphi * h1 * inv_rt2pi, err2, prec)
    return I1, I2, err1, err2, delta, two_m_ed2
end

function eval_I3_I4_rigorous(s::Arb, eta2::Arb, h2_inv::Int, R::Int, work_dps::Int; blk::Int=256)
    err3, err4, b_val, cb_val = strip_error_I3_I4(s, eta2, h2_inv, R)
    prec = dps_to_bits(work_dps)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    pi_a = arb_pi(prec)
    inv_rt2pi = one_a / sqrt(two_a * pi_a)
    ln2 = log(two_a)
    h2 = one_a / Arb(h2_inv, prec=prec)
    N2 = R * h2_inv

    s_psi = Arb(0, prec=prec)
    s_lc = Arb(0, prec=prec)

    for b_start in 1:blk:N2
        b_end = min(N2, b_start + blk - 1)
        drop = (215 * Int64(b_start) * Int64(b_start)) ÷ (1000 * Int64(h2_inv) * Int64(h2_inv))
        dps_b = max(45, work_dps - Int(drop))
        pb = dps_to_bits(dps_b)
        s_b = Arb(s, prec=pb)
        h2_b = Arb(h2, prec=pb)
        one_b = Arb(1, prec=pb)
        two_b = Arb(2, prec=pb)
        ln2_b = Arb(ln2, prec=pb)
        z0 = Arb(b_start, prec=pb) * h2_b
        gauss = exp(-z0 * z0 / two_b)
        g_step = exp(-h2_b * h2_b)
        g_ratio = exp(-(two_b * z0 + h2_b) * h2_b / two_b)
        w = s_b * z0
        w_step = s_b * h2_b
        e2 = exp(-two_b * w)
        e2_step = exp(-two_b * w_step)
        loc_p = Arb(0, prec=pb)
        loc_c = Arb(0, prec=pb)
        for _ in b_start:b_end
            op = one_b + e2
            th = (one_b - e2) / op
            lc = w + log(op) - ln2_b
            loc_p = loc_p + two_b * gauss * (th * th)
            loc_c = loc_c + two_b * gauss * lc
            gauss = gauss * g_ratio
            g_ratio = g_ratio * g_step
            w = w + w_step
            e2 = e2 * e2_step
        end
        s_psi = s_psi + Arb(loc_p, prec=prec)
        s_lc = s_lc + Arb(loc_c, prec=prec)
    end

    I3 = add_sym_err(s_psi * h2 * inv_rt2pi, err3, prec)
    I4 = add_sym_err(s_lc * h2 * inv_rt2pi, err4, prec)
    return I3, I4, err3, err4, b_val, cb_val
end

function eval_derivs_rigorous(alpha_box::Arb, q_box::Arb, eta1::Arb, eta2::Arb, h1_inv::Int, h2_inv::Int, R::Int, work_dps::Int)
    prec = dps_to_bits(work_dps)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    three_a = Arb(3, prec=prec)
    pi_a = arb_pi(prec)
    rt2 = sqrt(two_a)
    inv_rt2pi = one_a / sqrt(two_a * pi_a)
    ab = Arb(alpha_box, prec=prec)
    qb = Arb(q_box, prec=prec)
    c_box = sqrt(qb / (one_a - qb))
    I1_box, I2_box, _, _, _, _ = eval_I1_I2_rigorous(c_box, eta1, h1_inv, R, work_dps; blk=128)
    qhat_box = ab / (one_a - qb) * I1_box
    s_box = sqrt(qhat_box)

    err5, err6 = strip_error_derivs(c_box, s_box, eta1, eta2, h1_inv, h2_inv, R)
    h1 = one_a / Arb(h1_inv, prec=prec)
    N1 = R * h1_inv
    sum_dI1 = Arb(0, prec=prec)
    erfc_buf = Arb(prec=prec)
    for k in 1:N1
        z = Arb(k, prec=prec) * h1
        gauss = exp(-z * z / two_a)
        cz = c_box * z
        u = cz / rt2
        Arblib.hypgeom_erfc!(erfc_buf, u)
        phi_neg = erfc_buf / two_a
        phi_pos = one_a - phi_neg
        phi_val = exp(-u * u) * inv_rt2pi
        r_pos = phi_val / phi_pos
        r_neg = phi_val / phi_neg
        term_pos = -two_a * z * (r_pos * r_pos) * (cz + r_pos)
        term_neg = two_a * z * (r_neg * r_neg) * (r_neg - cz)
        sum_dI1 = sum_dI1 + gauss * (term_pos + term_neg)
    end
    dI1_dc = add_sym_err(sum_dI1 * h1 * inv_rt2pi, err5, prec)

    dc_dq = one_a / (two_a * c_box * (one_a - qb) * (one_a - qb))
    dqhat_dq = ab / ((one_a - qb) * (one_a - qb)) * I1_box + ab / (one_a - qb) * dc_dq * dI1_dc

    h2 = one_a / Arb(h2_inv, prec=prec)
    N2 = R * h2_inv
    sum_dpsi = one_a
    for k in 1:N2
        z = Arb(k, prec=prec) * h2
        gauss = exp(-z * z / two_a)
        w = s_box * z
        th = tanh(w)
        th2 = th * th
        sech2 = one_a - th2
        sum_dpsi = sum_dpsi + two_a * gauss * sech2 * (one_a - three_a * th2)
    end
    dPsi_dqhat = add_sym_err(sum_dpsi * h2 * inv_rt2pi, err6, prec)
    dPsi_dq = dPsi_dqhat * dqhat_dq
    return dqhat_dq, dPsi_dq, I2_box
end

function eval_system_rigorous(alpha::Arb, q::Arb, eta1::Arb, eta2::Arb, h1_inv::Int, h2_inv::Int, R::Int, work_dps::Int)
    prec = dps_to_bits(work_dps)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    a_v = Arb(alpha, prec=prec)
    q_v = Arb(q, prec=prec)
    c = sqrt(q_v / (one_a - q_v))
    I1, I2, e1, e2, delta, two_m_ed2 = eval_I1_I2_rigorous(c, eta1, h1_inv, R, work_dps)
    qhat = a_v / (one_a - q_v) * I1
    s = sqrt(qhat)
    I3, I4, e3, e4, b_val, cb_val = eval_I3_I4_rigorous(s, eta2, h2_inv, R, work_dps)
    G = log(two_a) - qhat * (one_a - q_v) / two_a + I4 + a_v * I2
    return (
        qhat=qhat,
        I2=I2,
        Psi=I3,
        G=G,
        err_max_12=max(e1, e2),
        err_max_34=max(e3, e4),
        delta=delta,
        two_m_ed2=two_m_ed2,
        b=b_val,
        cb=cb_val,
    )
end

function verify_certificate_dict(cert::Dict{String, Any}; verbose::Bool=true)
    reject_json_floats(cert)
    if get(cert, "constant", "") != "C_80a"
        error("Unexpected constant: $(get(cert, "constant", ""))")
    end

    P_dec = Int(parse_exact_bigint(cert["target_decimal_digits"], "target_decimal_digits"))
    if P_dec < 100; error("target_decimal_digits too small"); end

    alpha_lo_int = parse_exact_bigint(cert["alpha_lo_num_dec"], "alpha_lo_num_dec")
    alpha_hi_int = parse_exact_bigint(cert["alpha_hi_num_dec"], "alpha_hi_num_dec")
    ten_P = BigInt(10)^P_dec
    if !(alpha_lo_int > 0 && alpha_hi_int > alpha_lo_int && alpha_hi_int < ten_P)
        error("Pillar 0 failed: invalid alpha_lo / alpha_hi ordering")
    end

    # Pillar 0: Dual-sided live dominance
    if !(alpha_hi_int * (BigInt(10)^NW2026_UB_EXP) < NW2026_UB_NUM * ten_P)
        error("Pillar 0 failed: alpha_hi does not strictly beat live [NW2026-80a] 60-digit UB")
    end
    if !(alpha_lo_int * (BigInt(10)^TIR2026_V2_LB_EXP) > TIR2026_V2_LB_NUM * ten_P)
        error("Pillar 0 failed: alpha_lo does not strictly beat live [Tir2026-80a-v2] 100-digit LB")
    end

    fp = cert["fixed_point_brackets"]
    q_exp = Int(parse_exact_bigint(fp["q_dec_exp"], "q_dec_exp"))
    q_L_lo_int = parse_exact_bigint(fp["q_L_lo_num_dec"], "q_L_lo_num_dec")
    q_L_mid_int = parse_exact_bigint(fp["q_L_mid_num_dec"], "q_L_mid_num_dec")
    q_L_hi_int = parse_exact_bigint(fp["q_L_hi_num_dec"], "q_L_hi_num_dec")
    q_U_lo_int = parse_exact_bigint(fp["q_U_lo_num_dec"], "q_U_lo_num_dec")
    q_U_mid_int = parse_exact_bigint(fp["q_U_mid_num_dec"], "q_U_mid_num_dec")
    q_U_hi_int = parse_exact_bigint(fp["q_U_hi_num_dec"], "q_U_hi_num_dec")
    ten_q = BigInt(10)^q_exp
    if q_exp < (P_dec ÷ 2); error("Pillar 0 failed: q_dec_exp too small"); end
    if !(0 < q_L_lo_int && q_L_lo_int < q_L_mid_int && q_L_mid_int < q_L_hi_int && q_L_hi_int < ten_q)
        error("Pillar 0 failed: invalid q_L bracket ordering")
    end
    if !(0 < q_U_lo_int && q_U_lo_int < q_U_mid_int && q_U_mid_int < q_U_hi_int && q_U_hi_int < ten_q)
        error("Pillar 0 failed: invalid q_U bracket ordering")
    end

    qp = cert["quadrature_params"]
    eta1_num = parse_exact_bigint(qp["eta1_num"], "eta1_num")
    eta1_den = parse_exact_bigint(qp["eta1_den"], "eta1_den")
    eta2_num = parse_exact_bigint(qp["eta2_num"], "eta2_num")
    eta2_den = parse_exact_bigint(qp["eta2_den"], "eta2_den")
    main_dps = Int(parse_exact_bigint(qp["main_work_dps"], "main_work_dps"))
    main_h1 = Int(parse_exact_bigint(qp["main_h1_inv"], "main_h1_inv"))
    main_h2 = Int(parse_exact_bigint(qp["main_h2_inv"], "main_h2_inv"))
    main_R = Int(parse_exact_bigint(qp["main_R"], "main_R"))
    fp_dps = Int(parse_exact_bigint(qp["fp_work_dps"], "fp_work_dps"))
    fp_h1 = Int(parse_exact_bigint(qp["fp_h1_inv"], "fp_h1_inv"))
    fp_h2 = Int(parse_exact_bigint(qp["fp_h2_inv"], "fp_h2_inv"))
    fp_R = Int(parse_exact_bigint(qp["fp_R"], "fp_R"))
    d_dps = Int(parse_exact_bigint(qp["deriv_work_dps"], "deriv_work_dps"))
    d_h1 = Int(parse_exact_bigint(qp["deriv_h1_inv"], "deriv_h1_inv"))
    d_h2 = Int(parse_exact_bigint(qp["deriv_h2_inv"], "deriv_h2_inv"))
    d_R = Int(parse_exact_bigint(qp["deriv_R"], "deriv_R"))

    if !(eta1_num > 0 && eta1_den > 0 && eta2_num > 0 && eta2_den > 0)
        error("Pillar 1 failed: non-positive strip half-widths")
    end
    if main_dps < P_dec + 25 || fp_dps < q_exp + 20 || d_dps < 50
        error("Pillar 1 failed: insufficient working precision")
    end

    # Pillar 1a: Maclaurin erfc cross-check
    crosscheck_erfc_series()

    prec_m = dps_to_bits(main_dps)
    zero_m = Arb(0, prec=prec_m)
    one_m = Arb(1, prec=prec_m)
    two_m = Arb(2, prec=prec_m)
    eta1 = Arb(eta1_num, prec=prec_m) / Arb(eta1_den, prec=prec_m)
    eta2 = Arb(eta2_num, prec=prec_m) / Arb(eta2_den, prec=prec_m)
    ten_P_arb = Arb(ten_P, prec=prec_m)
    ten_q_arb = Arb(ten_q, prec=prec_m)

    alpha_lo = Arb(alpha_lo_int, prec=prec_m) / ten_P_arb
    alpha_hi = Arb(alpha_hi_int, prec=prec_m) / ten_P_arb
    q_L_lo = Arb(q_L_lo_int, prec=prec_m) / ten_q_arb
    q_L_mid = Arb(q_L_mid_int, prec=prec_m) / ten_q_arb
    q_L_hi = Arb(q_L_hi_int, prec=prec_m) / ten_q_arb
    q_U_lo = Arb(q_U_lo_int, prec=prec_m) / ten_q_arb
    q_U_mid = Arb(q_U_mid_int, prec=prec_m) / ten_q_arb
    q_U_hi = Arb(q_U_hi_int, prec=prec_m) / ten_q_arb

    # Pillar 2a: Box derivatives
    prec_d = dps_to_bits(d_dps)
    zero_d = Arb(0, prec=prec_d)
    one_d = Arb(1, prec=prec_d)
    alpha_box = arb_hull(alpha_lo, alpha_hi, prec_d)
    q_min_int = min(q_L_lo_int, q_U_lo_int)
    q_max_int = max(q_L_hi_int, q_U_hi_int)
    q_box = arb_hull(
        Arb(q_min_int, prec=prec_d) / Arb(ten_q, prec=prec_d),
        Arb(q_max_int, prec=prec_d) / Arb(ten_q, prec=prec_d),
        prec_d,
    )
    dqhat_dq_box, dPsi_dq_box, I2_box = eval_derivs_rigorous(
        alpha_box, q_box, eta1, eta2, d_h1, d_h2, d_R, d_dps
    )
    if !(dqhat_dq_box > zero_d)
        error("Pillar 2a failed: dqhat/dq not strictly positive on box")
    end
    if !(dPsi_dq_box > zero_d && dPsi_dq_box < one_d)
        error("Pillar 2a failed: contraction slope dPsi/dq not strictly in (0, 1)")
    end
    if !(I2_box < zero_d)
        error("Pillar 4 failed: dG/dalpha = I2(c) not strictly negative on box")
    end
    D_qhat = Arb(Arblib.ubound(Arb, dqhat_dq_box), prec=prec_m)

    # Pillar 2b: 535-dps IVT fixed points
    prec_fp = dps_to_bits(fp_dps)
    zero_fp = Arb(0, prec=prec_fp)
    res_L_lo = eval_system_rigorous(alpha_lo, q_L_lo, eta1, eta2, fp_h1, fp_h2, fp_R, fp_dps)
    res_L_hi = eval_system_rigorous(alpha_lo, q_L_hi, eta1, eta2, fp_h1, fp_h2, fp_R, fp_dps)
    f_L_lo = res_L_lo.Psi - Arb(q_L_lo, prec=prec_fp)
    f_L_hi = res_L_hi.Psi - Arb(q_L_hi, prec=prec_fp)
    if !(f_L_lo > zero_fp && f_L_hi < zero_fp)
        error("Pillar 2b failed: lower-endpoint fixed point q_L not bracketed by IVT")
    end

    res_U_lo = eval_system_rigorous(alpha_hi, q_U_lo, eta1, eta2, fp_h1, fp_h2, fp_R, fp_dps)
    res_U_hi = eval_system_rigorous(alpha_hi, q_U_hi, eta1, eta2, fp_h1, fp_h2, fp_R, fp_dps)
    f_U_lo = res_U_lo.Psi - Arb(q_U_lo, prec=prec_fp)
    f_U_hi = res_U_hi.Psi - Arb(q_U_hi, prec=prec_fp)
    if !(f_U_lo > zero_fp && f_U_hi < zero_fp)
        error("Pillar 2b failed: upper-endpoint fixed point q_U not bracketed by IVT")
    end

    Delta_L = Arb(max(Arblib.ubound(Arb, f_L_lo), Arblib.ubound(Arb, -f_L_hi)), prec=prec_m)
    Delta_U = Arb(max(Arblib.ubound(Arb, f_U_lo), Arblib.ubound(Arb, -f_U_hi)), prec=prec_m)
    h_L = Arb(max(q_L_mid_int - q_L_lo_int, q_L_hi_int - q_L_mid_int), prec=prec_m) / ten_q_arb
    h_U = Arb(max(q_U_mid_int - q_U_lo_int, q_U_hi_int - q_U_mid_int), prec=prec_m) / ten_q_arb
    eps_env_L = Arblib.ubound(Arb, (one_m / two_m) * D_qhat * Delta_L * h_L)
    eps_env_U = Arblib.ubound(Arb, (one_m / two_m) * D_qhat * Delta_U * h_U)

    # Pillar 3: 1,045-dps free-entropy sign certification
    res_main_L = eval_system_rigorous(alpha_lo, q_L_mid, eta1, eta2, main_h1, main_h2, main_R, main_dps)
    G_lo_cert = add_sym_err(res_main_L.G, eps_env_L, prec_m)
    if !(G_lo_cert > zero_m)
        error("Pillar 3 failed: G(alpha_lo, q_L) not strictly > 0 after envelope bound")
    end

    res_main_U = eval_system_rigorous(alpha_hi, q_U_mid, eta1, eta2, main_h1, main_h2, main_R, main_dps)
    G_hi_cert = add_sym_err(res_main_U.G, eps_env_U, prec_m)
    if !(G_hi_cert < zero_m)
        error("Pillar 3 failed: G(alpha_hi, q_U) not strictly < 0 after envelope bound")
    end

    # Pillar 4: Independent central FD check of Envelope Theorem
    q_test = Arb(564, prec=prec_d) / Arb(1000, prec=prec_d)
    a_test = Arb(833, prec=prec_d) / Arb(1000, prec=prec_d)
    h_fd = one_d / Arb(BigInt(10)^20, prec=prec_d)
    t_mid = eval_system_rigorous(a_test, q_test, eta1, eta2, d_h1, d_h2, d_R, d_dps)
    t_p = eval_system_rigorous(a_test, q_test + h_fd, eta1, eta2, d_h1, d_h2, d_R, d_dps)
    t_m = eval_system_rigorous(a_test, q_test - h_fd, eta1, eta2, d_h1, d_h2, d_R, d_dps)
    dqh_t, _, _ = eval_derivs_rigorous(a_test, q_test, eta1, eta2, d_h1, d_h2, d_R, d_dps)
    fd_dG = (t_p.G - t_m.G) / (Arb(2, prec=prec_d) * h_fd)
    env_dG = dqh_t * (q_test - t_mid.Psi) / Arb(2, prec=prec_d)
    env_diff = abs(fd_dG - env_dG)
    if !(env_diff < one_d / Arb(BigInt(10)^30, prec=prec_d))
        error("Pillar 4 failed: Envelope Theorem identity finite-difference mismatch")
    end

    if verbose
        prec_p = dps_to_bits(120)
        ub_gain = Arb(NW2026_UB_NUM, prec=prec_p) / Arb(BigInt(10)^NW2026_UB_EXP, prec=prec_p) - Arb(alpha_hi_int, prec=prec_p) / Arb(ten_P, prec=prec_p)
        lb_gain = Arb(alpha_lo_int, prec=prec_p) / Arb(ten_P, prec=prec_p) - Arb(TIR2026_V2_LB_NUM, prec=prec_p) / Arb(BigInt(10)^TIR2026_V2_LB_EXP, prec=prec_p)
        s_lo = lpad(string(alpha_lo_int), P_dec, '0')
        s_hi = lpad(string(alpha_hi_int), P_dec, '0')
        shared = 0
        for i in 1:min(length(s_lo), length(s_hi))
            if s_lo[i] == s_hi[i]; shared += 1; else; break; end
        end
        println("  [Pillar 0] Params & Dual-Sided Live Dominance PASS: width = $(alpha_hi_int - alpha_lo_int) * 10^(-$P_dec)")
        println("             UB gain over [NW2026-80a] (60d):     $(fmt_arb(ub_gain)) (+$(P_dec - NW2026_UB_EXP) new certified digits)")
        println("             LB gain over [Tir2026-80a-v2] (100d): $(fmt_arb(lb_gain)) (+$(P_dec - TIR2026_V2_LB_EXP) new certified digits)")
        println("  [Pillar 1] erfc Maclaurin Cross-Check (5 pts) & Strip Bounds PASS:")
        println("             delta <= $(fmt_arb(Arblib.ubound(Arb, res_main_L.delta))), 2-exp(delta^2) >= $(fmt_arb(Arblib.lbound(Arb, res_main_L.two_m_ed2)))")
        println("             s*eta2 <= $(fmt_arb(Arblib.ubound(Arb, res_main_L.b))) < pi/2, cos(s*eta2) >= $(fmt_arb(Arblib.lbound(Arb, res_main_L.cb)))")
        println("             main strip+tail err12 <= $(fmt_arb(res_main_L.err_max_12)), err34 <= $(fmt_arb(res_main_L.err_max_34))")
        println("  [Pillar 2] Box Derivatives & 535-dps IVT Fixed Points PASS:")
        println("             dqhat/dq in [$(fmt_arb(Arblib.lbound(Arb, dqhat_dq_box))), $(fmt_arb(Arblib.ubound(Arb, dqhat_dq_box)))], dPsi/dq in [$(fmt_arb(Arblib.lbound(Arb, dPsi_dq_box))), $(fmt_arb(Arblib.ubound(Arb, dPsi_dq_box)))] < 1")
        println("             q_L IVT: f_lo >= $(fmt_arb(Arblib.lbound(Arb, f_L_lo))), f_hi <= $(fmt_arb(Arblib.ubound(Arb, f_L_hi))) | eps_env_L <= $(fmt_arb(eps_env_L))")
        println("             q_U IVT: f_lo >= $(fmt_arb(Arblib.lbound(Arb, f_U_lo))), f_hi <= $(fmt_arb(Arblib.ubound(Arb, f_U_hi))) | eps_env_U <= $(fmt_arb(eps_env_U))")
        println("  [Pillar 3] 1,045-dps Free-Entropy Sign Certification PASS:")
        println("             G(alpha_lo, q_L) >= $(fmt_arb(Arblib.lbound(Arb, G_lo_cert))) > 0")
        println("             G(alpha_hi, q_U) <= $(fmt_arb(Arblib.ubound(Arb, G_hi_cert))) < 0")
        println("  [Pillar 4] Global Monotonicity & Envelope Check PASS: I2 <= $(fmt_arb(Arblib.ubound(Arb, I2_box))) < 0, |FD-Env| <= $(fmt_arb(Arblib.ubound(Arb, env_diff)))")
        println("             shared frac digits = $shared | prefix = 0.$(s_lo[1:60])... | suffix = ...$(s_lo[end-19:end]) / ...$(s_hi[end-19:end])")
    end
    return true
end

function run_negative_controls(cert::Dict{String, Any})
    controls = Vector{Tuple{String, Any}}()
    push!(controls, ("1_json_float_injected", "RAW_FLOAT"))

    c2 = deepcopy(cert)
    c2["constant"] = "C_80b"
    push!(controls, ("2_wrong_constant_id", c2))

    c3 = deepcopy(cert)
    c3["alpha_lo_num_dec"] = cert["alpha_hi_num_dec"]
    push!(controls, ("3_degenerate_alpha_bracket", c3))

    c4 = deepcopy(cert)
    c4["quadrature_params"]["eta1_num"] = BigInt(23)
    c4["quadrature_params"]["eta1_den"] = BigInt(20)
    push!(controls, ("4_eta1_exceeds_erfc_zero_free_strip", c4))

    c5 = deepcopy(cert)
    c5["quadrature_params"]["eta2_num"] = BigInt(11)
    c5["quadrature_params"]["eta2_den"] = BigInt(10)
    push!(controls, ("5_eta2_exceeds_tanh_pole_strip", c5))

    c6 = deepcopy(cert)
    c6["fixed_point_brackets"]["q_L_lo_num_dec"] = string(parse(BigInt, cert["fixed_point_brackets"]["q_L_lo_num_dec"]) + 10)
    c6["fixed_point_brackets"]["q_L_mid_num_dec"] = string(parse(BigInt, cert["fixed_point_brackets"]["q_L_mid_num_dec"]) + 10)
    c6["fixed_point_brackets"]["q_L_hi_num_dec"] = string(parse(BigInt, cert["fixed_point_brackets"]["q_L_hi_num_dec"]) + 10)
    push!(controls, ("6_shifted_q_L_bracket_fails_IVT", c6))

    c7 = deepcopy(cert)
    c7["fixed_point_brackets"]["q_U_lo_num_dec"] = string(parse(BigInt, cert["fixed_point_brackets"]["q_U_lo_num_dec"]) - 10)
    c7["fixed_point_brackets"]["q_U_mid_num_dec"] = string(parse(BigInt, cert["fixed_point_brackets"]["q_U_mid_num_dec"]) - 10)
    c7["fixed_point_brackets"]["q_U_hi_num_dec"] = string(parse(BigInt, cert["fixed_point_brackets"]["q_U_hi_num_dec"]) - 10)
    push!(controls, ("7_shifted_q_U_bracket_fails_IVT", c7))

    c8 = deepcopy(cert)
    c8["quadrature_params"]["fp_h1_inv"] = BigInt(50)
    push!(controls, ("8_coarse_fp_quadrature_aliasing_blows_up_IVT", c8))

    c9 = deepcopy(cert)
    c9["alpha_lo_num_dec"] = string(parse(BigInt, cert["alpha_lo_num_dec"]) + 1)
    c9["alpha_hi_num_dec"] = string(parse(BigInt, cert["alpha_hi_num_dec"]) + 1)
    push!(controls, ("9_alpha_lo_pushed_past_root_fails_G_pos", c9))

    c10 = deepcopy(cert)
    c10["alpha_lo_num_dec"] = string(parse(BigInt, cert["alpha_lo_num_dec"]) - 1)
    c10["alpha_hi_num_dec"] = string(parse(BigInt, cert["alpha_hi_num_dec"]) - 1)
    push!(controls, ("10_alpha_hi_pushed_below_root_fails_G_neg", c10))

    rejected = 0
    for (name, payload) in controls
        did_reject = false
        reason = ""
        try
            if payload == "RAW_FLOAT"
                parse_strict_json("{\"alpha\": 0.833}")
            else
                verify_certificate_dict(payload; verbose=false)
            end
        catch e
            did_reject = true
            reason = sprint(showerror, e)
        end
        if !did_reject
            error("NEGATIVE CONTROL FAILED TO REJECT: $name")
        end
        rejected += 1
        println("  [NEG-CTRL PASS] $name: rejected ($reason)")
    end
    if rejected != length(controls)
        error("Negative control count mismatch: $rejected/$(length(controls))")
    end
    println("ALL $rejected/$(length(controls)) ADVERSARIAL NEGATIVE CONTROLS REJECTED!")
end

function main()
    t0 = time_ns()
    if length(ARGS) < 1
        error("Usage: julia verify_c80a_engine2.jl <cert_c80a.json>")
    end
    cert_path = ARGS[1]
    raw_bytes = read(cert_path)
    sha = bytes2hex(sha256(raw_bytes))
    println("Certificate: $cert_path ($(length(raw_bytes)) bytes)")
    println("SHA-256:     $sha")

    cert = parse_strict_json(String(raw_bytes))
    t1 = time_ns()
    verify_certificate_dict(cert; verbose=true)
    t_ver_ms = (time_ns() - t1) ÷ 1_000_000
    println("MAIN CERTIFICATE VERIFICATION: PASS ($(t_ver_ms) ms)")

    println("Running 10 adversarial negative controls...")
    run_negative_controls(cert)
    t_tot_ms = (time_ns() - t0) ÷ 1_000_000
    println("ENGINE 2 COMPLETE: PASS (total $(t_tot_ms) ms)")
end

main()
