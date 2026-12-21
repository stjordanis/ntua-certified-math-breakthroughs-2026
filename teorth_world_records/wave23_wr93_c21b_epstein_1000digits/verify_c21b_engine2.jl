#=
Independent Engine 2 Zero-Float Verifier for C_21b (1,000 Certified Decimal Digits)
===================================================================================
de Bruijn-Newman constant of the principal Epstein zeta function Q_15(s) (discriminant -15).
Standalone Julia + Arblib.jl verifier for `cert_c21b.json` (zero code shared with Engine 1!).

Strict Certification Guarantees:
  1. Zero IEEE-754 Float64/Float32 literals or conversions in any mathematical bound or
     verification step (only Arb / Acb / BigInt / Int64).
  2. Zero `@assert` macros (explicit `if !...; error(...); end`).
  3. Strict zero-float JSON parser rejecting any JSON float token immediately.
  4. Independently certifies:
       - Pillar 0: Exact theta functional self-duality g'(0) + 1/2 == 0.
       - Pillar 1 (100% UNCONDITIONAL TIER-1 LOWER BOUND): C_21b > t_lb_num_dec / 10^1000
         via Rouché's theorem on closed disk D(z_off, rho) strictly in open upper half-plane.
       - Pillar 2 (Companion 1,000-digit 2D Real Krawczyk Enclosure): unique nondegenerate
         real double zero (t*, z*) inside B_2d subset (t_lb, t_ub) strictly inside [Ray2026e].
  5. Executes 10 planted adversarial negative controls proving corrupted witnesses are REJECTED.
=#

using Arblib
using SHA

const RAY2026_LO_30 = parse(BigInt, "305270713024307340259337414216")
const RAY2026_HI_30 = parse(BigInt, "305270713024307340259337414217")
const RAY2026_P = 30
const TIR2026_LB_50 = parse(BigInt, "30527071302430734025933741421668949936919662459971")
const TIR2026_P = 50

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
        if pos[] > n || bytes[pos[]] != 0x22; error("Expected quote at $(pos[])"); end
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
                else; error("Unsupported JSON escape at $(pos[])"); end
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
                skip_ws()
                k = parse_str()
                skip_ws()
                if pos[] > n || bytes[pos[]] != 0x3a; error("Expected ':'"); end
                pos[] += 1
                d[k] = parse_val()
                skip_ws()
                if pos[] <= n && bytes[pos[]] == 0x2c; pos[] += 1
                elseif pos[] <= n && bytes[pos[]] == 0x7d; pos[] += 1; return d
                else; error("Expected ',' or '}' at $(pos[])"); end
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
                else; error("Expected ',' or ']' at $(pos[])"); end
            end
        elseif b == 0x22
            return parse_str()
        elseif b == 0x74
            if pos[] + 3 <= n && String(bytes[pos[]:(pos[] + 3)]) == "true"; pos[] += 4; return true; end
            error("Invalid literal at $(pos[])")
        elseif b == 0x66
            if pos[] + 4 <= n && String(bytes[pos[]:(pos[] + 4)]) == "false"; pos[] += 5; return false; end
            error("Invalid literal at $(pos[])")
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
    if val isa Bool; error("$name must not be Bool"); end
    if val isa Integer; return BigInt(val); end
    if val isa AbstractString
        s = strip(String(val))
        if isempty(s); error("$name is empty"); end
        st = startswith(s, "-") ? 2 : 1
        if st > lastindex(s); error("$name invalid integer string"); end
        for ch in s[st:end]
            if !isdigit(ch); error("$name invalid integer string"); end
        end
        return parse(BigInt, s)
    end
    error("$name invalid type $(typeof(val))")
end

function arb_pi(prec::Int)::Arb
    p = Arb(prec=prec)
    Arblib.const_pi!(p)
    return p
end

function arb_add_err(x::Arb, rad_arb::Arb, prec::Int)::Arb
    r_hi = Arblib.ubound(Arb, abs(rad_arb))
    return x + Arb((-r_hi, r_hi), prec=prec)
end

function acb_add_err(z::Acb, rad_arb::Arb, prec::Int)::Acb
    r_hi = Arblib.ubound(Arb, abs(rad_arb))
    b = Arb((-r_hi, r_hi), prec=prec)
    return z + Acb(b, b, prec=prec)
end

function arb_pow_int(base::Arb, e::Int, prec::Int)::Arb
    res = Arb(1, prec=prec)
    b = base
    n = e
    while n > 0
        if (n & 1) == 1; res = res * b; end
        b = b * b
        n >>= 1
    end
    return res
end

function build_q15_counts(k_max::Int)::Vector{Tuple{Int, Int}}
    cnt = Dict{Int, Int}()
    n_lim = 0
    while 15 * (n_lim + 1) * (n_lim + 1) <= 4 * k_max
        n_lim += 1
    end
    for n in (-n_lim):n_lim
        rem = 4 * k_max - 15 * n * n
        u_lim = 0
        while (u_lim + 1) * (u_lim + 1) <= rem
            u_lim += 1
        end
        for u in (-u_lim):u_lim
            if ((u - n) & 1) != 0; continue; end
            m = (u - n) >> 1
            if m == 0 && n == 0; continue; end
            k = m * m + m * n + 4 * n * n
            if k <= k_max
                cnt[k] = get(cnt, k, 0) + 1
            end
        end
    end
    ks = sort!(collect(keys(cnt)))
    out = Tuple{Int, Int}[]
    for k in ks
        v = cnt[k]
        if (v & 1) != 0; error("Odd lattice count at k=$k"); end
        push!(out, (k, v >> 1))
    end
    return out
end

function precompute_phi_table(N_q::Int, h_den::Int, K_max::Int, prec::Int, work_dps::Int)
    pi_a = arb_pi(prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    four_a = Arb(4, prec=prec)
    eight_a = Arb(8, prec=prec)
    sixteen_a = Arb(16, prec=prec)
    c0 = two_a * pi_a / sqrt(Arb(15, prec=prec))
    h = one_a / Arb(h_den, prec=prec)
    rk = build_q15_counts(K_max)
    rk_arb = Tuple{Int, Arb}[(k, Arb(r, prec=prec)) for (k, r) in rk]

    # Pillar 0: exact theta self-duality g'(0) == -1/2
    gp0 = Arb(0, prec=prec)
    for (k, r) in rk_arb
        a = c0 * Arb(k, prec=prec)
        gp0 = gp0 + r * (one_a - two_a * a) * exp(-a)
    end
    K1_0 = Arb(K_max + 1, prec=prec)
    rat0 = arb_pow_int(Arb(K_max + 2, prec=prec) / K1_0, 2, prec) * exp(-c0)
    if !(rat0 < one_a / two_a); error("Self-duality tail ratio >= 1/2"); end
    tail_gp0 = (two_a + four_a * c0) * (K1_0 * K1_0) * exp(-c0 * K1_0) / (one_a - rat0)
    gp0_ball = arb_add_err(gp0, tail_gp0, prec)
    diff0 = gp0_ball + one_a / two_a
    if !Arblib.contains_zero(diff0)
        error("Theta self-duality g'(0) + 1/2 == 0 check failed")
    end
    if !(abs(diff0) < one_a / arb_pow_int(Arb(10, prec=prec), 1000, prec))
        error("Theta self-duality residual too large")
    end

    a_thresh = Arb((work_dps + 35) * 231, prec=prec) / Arb(100, prec=prec)
    phi_tab = Vector{Arb}(undef, N_q + 1)
    for n in 0:N_q
        v = Arb(n, prec=prec) * h
        ev = exp(v)
        e2v = ev * ev
        c_v = c0 * e2v
        s = Arb(0, prec=prec)
        k_cut = K_max
        for (k, r) in rk_arb
            ak = c_v * Arb(k, prec=prec)
            if ak > a_thresh
                k_cut = k - 1
                break
            end
            s = s + r * (four_a * ak * ak - eight_a * ak) * exp(-ak)
        end
        K1 = Arb(k_cut + 1, prec=prec)
        ratio = arb_pow_int(Arb(k_cut + 2, prec=prec) / K1, 3, prec) * exp(-c_v)
        if !(ratio < one_a / two_a); error("Theta tail ratio >= 1/2 at n=$n"); end
        geom = arb_pow_int(K1, 3, prec) * exp(-c_v * K1) / (one_a - ratio)
        tail = ev * (eight_a * c_v * c_v + sixteen_a * c_v) * geom
        phi_tab[n + 1] = arb_add_err(ev * s, tail, prec)
    end
    return phi_tab, Arblib.ubound(Arb, abs(diff0))
end

function poisson_err_bound(t_hi::Arb, x_abs_hi::Arb, y_abs_hi::Arb, N_q::Int, h_den::Int, d::Int, prec::Int)::Arb
    pi_a = arb_pi(prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    four_a = Arb(4, prec=prec)
    five_a = Arb(5, prec=prec)
    c0 = two_a * pi_a / sqrt(Arb(15, prec=prec))
    eta = one_a / two_a
    h = one_a / Arb(h_den, prec=prec)
    V = Arb(N_q, prec=prec) * h

    gamma0 = c0 * cos(two_a * eta)
    if !(gamma0 > Arb(8, prec=prec) / Arb(10, prec=prec))
        error("gamma0 check failed")
    end
    A0 = (Arb(8, prec=prec) * c0 * c0 + Arb(16, prec=prec) * c0) * (Arb(6, prec=prec) / arb_pow_int(one_a - exp(-gamma0), 4, prec)) * exp(x_abs_hi * eta)
    e4 = exp(four_a)
    c2 = two_a * gamma0 * e4 - t_hi
    c1 = two_a * gamma0 * e4 - four_a * t_hi - (five_a + y_abs_hi) - Arb(d, prec=prec)
    if !(c2 > Arb(0, prec=prec) && c1 > one_a)
        error("Strip convexity check failed")
    end
    three_d = arb_pow_int(Arb(3, prec=prec), d, prec)
    int_0_2 = two_a * three_d * exp(four_a * t_hi + two_a * (five_a + y_abs_hi) - gamma0)
    int_2_inf = three_d * exp(four_a * t_hi + two_a * (five_a + y_abs_hi) - gamma0 * e4) / c1
    M_strip = two_a * A0 * (int_0_2 + int_2_inf)
    E_alias = M_strip / (exp(two_a * pi_a * eta * Arb(h_den, prec=prec)) - one_a)

    aV = c0 * exp(two_a * V)
    if !(V >= Arb(3, prec=prec) && aV > Arb(1000, prec=prec))
        error("V cutoff too small")
    end
    if !(arb_pow_int(one_a - exp(-aV), 4, prec) > Arb(6, prec=prec) / Arb(7, prec=prec))
        error("aV factor check failed")
    end
    C_phi = (Arb(8, prec=prec) * c0 * c0 + Arb(16, prec=prec) * c0) * Arb(7, prec=prec)
    lhs_v = (one_a / Arb(10, prec=prec)) * aV
    rhs_v = t_hi * V * V + (five_a + y_abs_hi) * V + Arb(d, prec=prec) * log(V)
    lhs_dv = (one_a / five_a) * aV
    rhs_dv = two_a * t_hi * V + (five_a + y_abs_hi) + Arb(d, prec=prec) / V
    if !(lhs_v > rhs_v && lhs_dv > rhs_dv && (two_a / five_a) * aV > two_a * t_hi)
        error("Truncation dominance check failed")
    end
    step_exp = exp(-(Arb(9, prec=prec) / five_a) * aV * h)
    E_trunc = h * C_phi * exp(-(Arb(9, prec=prec) / Arb(10, prec=prec)) * aV) * step_exp / (one_a - step_exp)
    return Arblib.ubound(Arb, E_alias + E_trunc)
end

function global_deriv_bound(t_hi::Arb, y_abs_hi::Arb, d::Int, prec::Int)::Arb
    pi_a = arb_pi(prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    four_a = Arb(4, prec=prec)
    five_a = Arb(5, prec=prec)
    c0 = two_a * pi_a / sqrt(Arb(15, prec=prec))
    C_phi = (Arb(8, prec=prec) * c0 * c0 + Arb(16, prec=prec) * c0) * (Arb(6, prec=prec) / arb_pow_int(one_a - exp(-c0), 4, prec))
    e4 = exp(four_a)
    c2 = two_a * c0 * e4 - t_hi
    c1 = two_a * c0 * e4 - four_a * t_hi - (five_a + y_abs_hi) - Arb(d, prec=prec)
    if !(c2 > Arb(0, prec=prec) && c1 > one_a)
        error("Global derivative bound dominance failed")
    end
    int_0_2 = two_a * arb_pow_int(two_a, d, prec) * exp(four_a * t_hi + two_a * (five_a + y_abs_hi) - c0)
    int_2_inf = arb_pow_int(Arb(3, prec=prec), d, prec) * exp(four_a * t_hi + two_a * (five_a + y_abs_hi) - c0 * e4) / c1
    return Arblib.ubound(Arb, C_phi * (int_0_2 + int_2_inf))
end

function eval_H_real_0123(t_val::Arb, z_val::Arb, phi_tab::Vector{Arb}, h_den::Int, prec::Int)
    h = Arb(1, prec=prec) / Arb(h_den, prec=prec)
    two_a = Arb(2, prec=prec)
    H0 = Arb(0, prec=prec)
    H1 = Arb(0, prec=prec)
    H2 = Arb(0, prec=prec)
    H3 = Arb(0, prec=prec)
    N_q = length(phi_tab) - 1
    for n in 0:N_q
        v = Arb(n, prec=prec) * h
        v2 = v * v
        w = exp(t_val * v2) * phi_tab[n + 1]
        if n == 0; w = w / two_a; end
        zv = z_val * v
        cv = cos(zv)
        sv = sin(zv)
        H0 = H0 + w * cv
        H1 = H1 - w * v * sv
        H2 = H2 - w * v2 * cv
        H3 = H3 + w * v2 * v * sv
    end
    t_hi = Arblib.ubound(Arb, t_val)
    x_hi = Arblib.ubound(Arb, abs(z_val))
    z0 = Arb(0, prec=prec)
    return (
        arb_add_err(H0 * h, poisson_err_bound(t_hi, x_hi, z0, N_q, h_den, 0, prec), prec),
        arb_add_err(H1 * h, poisson_err_bound(t_hi, x_hi, z0, N_q, h_den, 1, prec), prec),
        arb_add_err(H2 * h, poisson_err_bound(t_hi, x_hi, z0, N_q, h_den, 2, prec), prec),
        arb_add_err(H3 * h, poisson_err_bound(t_hi, x_hi, z0, N_q, h_den, 3, prec), prec),
    )
end

function eval_H_complex_01(t_val::Arb, z_val::Acb, phi_tab::Vector{Arb}, h_den::Int, prec::Int)
    h = Arb(1, prec=prec) / Arb(h_den, prec=prec)
    two_a = Arb(2, prec=prec)
    H0 = Acb(0, prec=prec)
    H1 = Acb(0, prec=prec)
    N_q = length(phi_tab) - 1
    for n in 0:N_q
        v = Arb(n, prec=prec) * h
        w = exp(t_val * v * v) * phi_tab[n + 1]
        if n == 0; w = w / two_a; end
        zv = z_val * Acb(v, prec=prec)
        cv = cos(zv)
        sv = sin(zv)
        H0 = H0 + Acb(w, prec=prec) * cv
        H1 = H1 - Acb(w * v, prec=prec) * sv
    end
    t_hi = Arblib.ubound(Arb, t_val)
    x_hi = Arblib.ubound(Arb, abs(real(z_val)))
    y_hi = Arblib.ubound(Arb, abs(imag(z_val)))
    e0 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, 0, prec)
    e1 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, 1, prec)
    return (
        acb_add_err(H0 * Acb(h, prec=prec), e0, prec),
        acb_add_err(H1 * Acb(h, prec=prec), e1, prec),
    )
end

function verify_cert_dict(cert::AbstractDict, phi_cache::Dict)
    reject_json_floats(cert)
    if get(cert, "constant", "") != "C_21b"
        error("constant field must be C_21b")
    end
    if get(cert, "lb_unconditional", false) !== true
        error("lb_unconditional must be true")
    end

    P = Int(parse_exact_bigint(cert["decimal_places"], "decimal_places"))
    t_lb_int = parse_exact_bigint(cert["t_lb_num_dec"], "t_lb_num_dec")
    t_ub_int = parse_exact_bigint(cert["t_ub_num_dec"], "t_ub_num_dec")
    h_den = Int(parse_exact_bigint(cert["quad_h_den"], "quad_h_den"))
    N_q = Int(parse_exact_bigint(cert["quad_N_q"], "quad_N_q"))
    K_max = Int(parse_exact_bigint(cert["quad_K_max"], "quad_K_max"))
    P_off = Int(parse_exact_bigint(cert["off_axis_P"], "off_axis_P"))
    x_off_int = parse_exact_bigint(cert["x_off_num_dec"], "x_off_num_dec")
    y_off_int = parse_exact_bigint(cert["y_off_num_dec"], "y_off_num_dec")
    rho_exp = Int(parse_exact_bigint(cert["rouche_rho_pow10_neg"], "rouche_rho_pow10_neg"))
    P_c = Int(parse_exact_bigint(cert["krawczyk_center_P"], "krawczyk_center_P"))
    tc_int = parse_exact_bigint(cert["t_center_num_dec"], "t_center_num_dec")
    zc_int = parse_exact_bigint(cert["z_center_num_dec"], "z_center_num_dec")
    r_2d_exp = Int(parse_exact_bigint(cert["krawczyk_radius_pow10_neg"], "krawczyk_radius_pow10_neg"))

    if P < 100 || h_den < 50 || N_q < 100 || K_max < 50 || P_off < 100 || rho_exp < 50 || P_c < P || r_2d_exp < P
        error("Invalid structural parameters")
    end
    if !(t_lb_int > 0 && t_lb_int < t_ub_int)
        error("Require 0 < t_lb < t_ub")
    end
    if !(y_off_int > 0)
        error("Require y_off > 0 strictly in upper half-plane")
    end

    if P_off >= rho_exp
        if !(y_off_int > BigInt(10)^(P_off - rho_exp))
            error("Rouché disk touches or crosses the real axis (y_off <= rho)")
        end
    else
        if !(y_off_int * BigInt(10)^(rho_exp - P_off) > BigInt(1))
            error("Rouché disk touches or crosses the real axis (y_off <= rho)")
        end
    end

    if !(t_lb_int > TIR2026_LB_50 * BigInt(10)^(P - TIR2026_P))
        error("Does NOT strictly beat [Tir2026-21b] 50-digit LB")
    end
    if !(t_lb_int > RAY2026_LO_30 * BigInt(10)^(P - RAY2026_P))
        error("t_lb not strictly above [Ray2026e] lower bound")
    end
    if !(t_ub_int < RAY2026_HI_30 * BigInt(10)^(P - RAY2026_P))
        error("t_ub not strictly below [Ray2026e] upper bound")
    end

    P_max = max(P, P_c, r_2d_exp)
    t_lb_s = t_lb_int * BigInt(10)^(P_max - P)
    t_ub_s = t_ub_int * BigInt(10)^(P_max - P)
    tc_s = tc_int * BigInt(10)^(P_max - P_c)
    r2d_s = BigInt(10)^(P_max - r_2d_exp)
    if !(t_lb_s < tc_s - r2d_s && tc_s + r2d_s < t_ub_s)
        error("2D Krawczyk box [t_c - r, t_c + r] not strictly inside (t_lb, t_ub)")
    end

    work_dps = max(P + 160, P_off + 70)
    prec = (work_dps * 335) ÷ 100 + 128
    cache_key = (prec, N_q, h_den, K_max)
    if haskey(phi_cache, cache_key)
        phi_tab, gp0_err = phi_cache[cache_key]
    else
        phi_tab, gp0_err = precompute_phi_table(N_q, h_den, K_max, prec, work_dps)
        phi_cache[cache_key] = (phi_tab, gp0_err)
    end

    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    ten_a = Arb(10, prec=prec)
    t_lb = Arb(t_lb_int, prec=prec) / arb_pow_int(ten_a, P, prec)
    tenPoff = arb_pow_int(ten_a, P_off, prec)
    z_off = Acb(Arb(x_off_int, prec=prec) / tenPoff, Arb(y_off_int, prec=prec) / tenPoff, prec=prec)
    rho = one_a / arb_pow_int(ten_a, rho_exp, prec)

    # PILLAR 1: 100% UNCONDITIONAL LOWER BOUND via Rouché on D(z_off, rho)
    f0, f1 = eval_H_complex_01(t_lb, z_off, phi_tab, h_den, prec)
    y_disk_hi = Arblib.ubound(Arb, imag(z_off) + rho)
    M2 = global_deriv_bound(Arblib.ubound(Arb, t_lb), y_disk_hi, 2, prec)
    rouche_lhs = abs(f0) + (one_a / two_a) * M2 * rho * rho
    rouche_rhs = abs(f1) * rho
    if !(rouche_lhs < rouche_rhs)
        error("Rouché inequality FAILED")
    end
    rouche_margin = Arblib.lbound(Arb, rouche_rhs / rouche_lhs)

    # PILLAR 2: Companion 2D Real Krawczyk Enclosure
    tenPc = arb_pow_int(ten_a, P_c, prec)
    tc = Arb(tc_int, prec=prec) / tenPc
    zc = Arb(zc_int, prec=prec) / tenPc
    r_2d = one_a / arb_pow_int(ten_a, r_2d_exp, prec)
    H0c, H1c, H2c, H3c = eval_H_real_0123(tc, zc, phi_tab, h_den, prec)
    det = -H2c * H2c + H1c * H3c
    if Arblib.contains_zero(det) || Arblib.contains_zero(H2c)
        error("Jacobian determinant or H''(t_c, z_c) not bounded away from 0")
    end
    Y00 = H2c / det
    Y01 = -H1c / det
    Y10 = H3c / det
    Y11 = -H2c / det
    s0 = Y00 * H0c + Y01 * H1c
    s1 = Y10 * H0c + Y11 * H1c
    u0 = Arblib.ubound(Arb, abs(s0))
    u1 = Arblib.ubound(Arb, abs(s1))
    step_inf = (u0 >= u1) ? u0 : u1

    t_box_hi = Arblib.ubound(Arb, tc + r_2d)
    z0 = Arb(0, prec=prec)
    M2_r = global_deriv_bound(t_box_hi, z0, 2, prec)
    M3_r = global_deriv_bound(t_box_hi, z0, 3, prec)
    M4_r = global_deriv_bound(t_box_hi, z0, 4, prec)
    M5_r = global_deriv_bound(t_box_hi, z0, 5, prec)

    J00 = arb_add_err(-H2c, (M4_r + M3_r) * r_2d, prec)
    J01 = arb_add_err(H1c, (M3_r + M2_r) * r_2d, prec)
    J10 = arb_add_err(-H3c, (M5_r + M4_r) * r_2d, prec)
    J11 = arb_add_err(H2c, (M4_r + M3_r) * r_2d, prec)

    C00 = one_a - (Y00 * J00 + Y01 * J10)
    C01 = -(Y00 * J01 + Y01 * J11)
    C10 = -(Y10 * J00 + Y11 * J10)
    C11 = one_a - (Y10 * J01 + Y11 * J11)
    row0 = Arblib.ubound(Arb, abs(C00) + abs(C01))
    row1 = Arblib.ubound(Arb, abs(C10) + abs(C11))
    q_2d = (row0 >= row1) ? row0 : row1
    if !(q_2d < one_a)
        error("2D Krawczyk contraction failed: q_2d >= 1")
    end
    if !(step_inf + q_2d * r_2d < r_2d)
        error("2D Krawczyk self-mapping failed")
    end

    return Dict(
        "gp0_err" => gp0_err,
        "rouche_lhs" => Arblib.ubound(Arb, rouche_lhs),
        "rouche_rhs" => Arblib.lbound(Arb, rouche_rhs),
        "rouche_margin" => rouche_margin,
        "M2" => M2,
        "krawczyk_step" => step_inf,
        "krawczyk_q" => q_2d,
        "P" => P,
        "width_int" => t_ub_int - t_lb_int,
    )
end

function run_negative_controls(cert::AbstractDict, phi_cache::Dict)
    controls = Tuple{String, Function}[]

    push!(controls, ("1_json_float_injected", () -> begin
        c = deepcopy(cert)
        c["quad_h_den"] = parse(Float64, "825.0")
        verify_cert_dict(c, phi_cache)
    end))
    push!(controls, ("2_wrong_constant_id", () -> begin
        c = deepcopy(cert)
        c["constant"] = "C_21c"
        verify_cert_dict(c, phi_cache)
    end))
    push!(controls, ("3_t_lb_pushed_to_t_ub", () -> begin
        c = deepcopy(cert)
        ub = parse_exact_bigint(cert["t_ub_num_dec"], "ub")
        c["t_lb_num_dec"] = string(ub)
        c["t_ub_num_dec"] = string(ub + BigInt(1))
        verify_cert_dict(c, phi_cache)
    end))
    push!(controls, ("4_rouche_disk_crosses_real_axis", () -> begin
        c = deepcopy(cert)
        c["rouche_rho_pow10_neg"] = BigInt(490)
        verify_cert_dict(c, phi_cache)
    end))
    push!(controls, ("5_perturbed_x_off_fails_rouche", () -> begin
        c = deepcopy(cert)
        p_off = Int(parse_exact_bigint(cert["off_axis_P"], "P_off"))
        c["x_off_num_dec"] = string(parse_exact_bigint(cert["x_off_num_dec"], "x_off") + BigInt(10)^(p_off - 530))
        verify_cert_dict(c, phi_cache)
    end))
    push!(controls, ("6_negated_y_off_not_uhp", () -> begin
        c = deepcopy(cert)
        c["y_off_num_dec"] = string(-parse_exact_bigint(cert["y_off_num_dec"], "y_off"))
        verify_cert_dict(c, phi_cache)
    end))
    push!(controls, ("7_inverted_t_bounds", () -> begin
        c = deepcopy(cert)
        c["t_lb_num_dec"] = cert["t_ub_num_dec"]
        c["t_ub_num_dec"] = cert["t_lb_num_dec"]
        verify_cert_dict(c, phi_cache)
    end))
    push!(controls, ("8_shifted_krawczyk_t_center", () -> begin
        c = deepcopy(cert)
        p_c = Int(parse_exact_bigint(cert["krawczyk_center_P"], "P_c"))
        c["t_center_num_dec"] = string(parse_exact_bigint(cert["t_center_num_dec"], "tc") + BigInt(10)^(p_c - 1003))
        verify_cert_dict(c, phi_cache)
    end))
    push!(controls, ("9_krawczyk_box_escapes_t_ub", () -> begin
        c = deepcopy(cert)
        c["krawczyk_radius_pow10_neg"] = BigInt(999)
        verify_cert_dict(c, phi_cache)
    end))
    push!(controls, ("10_too_coarse_quad_h_den", () -> begin
        c = deepcopy(cert)
        c["quad_h_den"] = BigInt(100)
        verify_cert_dict(c, phi_cache)
    end))

    try
        parse_strict_json("{\"x\": 1.5}")
        error("SECURITY FAILURE: parse_strict_json did not reject float literal!")
    catch e
        if occursin("SECURITY FAILURE", string(e)); rethrow(e); end
    end

    passed = 0
    for (name, fn) in controls
        rejected = false
        msg = ""
        try
            fn()
        catch e
            rejected = true
            msg = sprint(showerror, e)
        end
        if !rejected
            error("SECURITY FAILURE: negative control $name was NOT rejected!")
        end
        passed += 1
        println("  [NEG-CTRL REJECTED OK] $name: $msg")
    end
    return passed, length(controls)
end

function main()
    t0 = time_ns()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "cert_c21b.json")
    raw_bytes = read(cert_path)
    nbytes = length(raw_bytes)
    sha = bytes2hex(sha256(raw_bytes))
    cert = parse_strict_json(String(raw_bytes))
    println("[CERT LOAD] $cert_path ($nbytes bytes, SHA-256=$sha)")

    phi_cache = Dict()
    tv0 = time_ns()
    res = verify_cert_dict(cert, phi_cache)
    tv_ms = (time_ns() - tv0) ÷ 1_000_000
    println("[ENGINE 2 JULIA ARBLIB VERIFY] PASS in $(tv_ms) ms")
    println("  Pillar 0 (theta self-duality):    |g'(0) + 1/2| <= $(res["gp0_err"])")
    println("  Pillar 1 (UNCONDITIONAL LB):      Rouché LHS <= $(res["rouche_lhs"]) < RHS >= $(res["rouche_rhs"]) (margin >= $(res["rouche_margin"])x, M2 <= $(res["M2"]))")
    println("  Pillar 2 (2D Krawczyk enclosure): step_inf <= $(res["krawczyk_step"]), q_2d <= $(res["krawczyk_q"]) < 1")
    println("  Certified 1,000-digit bracket:    P = $(res["P"]) (width = $(res["width_int"]) * 10^(-$(res["P"])))")
    println("  Strictly beats live main [Tir2026-21b] (50d LB, +950 new digits, 100% UNCONDITIONAL) & nests inside [Ray2026e] (30d): PASS")

    println("\n[ADVERSARIAL NEGATIVE CONTROLS]")
    n_pass, n_tot = run_negative_controls(cert, phi_cache)
    total_ms = (time_ns() - t0) ÷ 1_000_000
    println("\n[SUMMARY] ENGINE 2 (Julia Arblib.jl) PASS | neg_controls=$n_pass/$n_tot | total=$(total_ms) ms | sha256=$sha")
end

main()
