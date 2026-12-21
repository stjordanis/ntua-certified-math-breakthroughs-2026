#=
Independent Engine 2 Zero-Float Verifier for C_21c (1,000 Certified Decimal Digits)
===================================================================================
de Bruijn-Newman constant of the Davenport-Heilbronn function D(s).
Standalone Julia 1.12.7 + Arblib.jl verifier for `cert_c21c.json` (zero code shared with Engine 1!).

Strict Certification Guarantees:
  1. Zero IEEE-754 Float64/Float32 literals or conversions in any mathematical bound or
     verification step (only Arb / BigInt / Int64).
  2. Zero `@assert` macros used for proof obligations (explicit `if !...; error(...); end`).
  3. Strict zero-float JSON parser rejecting any JSON float literal immediately.
  4. Self-contained Analytic-Strip Poisson Summation quadrature (eta = 1/4 < pi/8) with
     explicit closed-form theta-series tail, horizontal strip aliasing bound, discrete
     quadrature tail bound, and global derivative bounds M_3, M_4, M_5.
  5. Certifies ALL 3 pillars:
       - Pillar 0: Exact modular theta functional equation theta_DH(2/3) == (3/2)^(3/2) * theta_DH(3/2).
       - Pillar 1 (100% UNCONDITIONAL TIER-1 LOWER BOUND): C_21c > t_lb_num_dec / 10^1000
                   via Rouche's theorem on D(z_off, rho) subset {Im(z) > 0} (+880 digits over live 120d).
       - Pillar 2 (Companion 1,000-digit 2D Real Krawczyk Double-Zero Enclosure):
                   Unique nondegenerate real double zero (t*, z*) inside B_2d subset (t_lb, t_ub),
                   strictly nested inside [Ray2026f] Theorem 2.2's 30-digit global-threshold box.
  6. Executes 10 planted adversarial negative controls proving corrupted witnesses are REJECTED.
=#

using Arblib
using SHA

# Live upstream bounds on teorth/optimizationproblems main (5196f843, 2026-12-21):
const RAY2026_LO_30 = parse(BigInt, "230607361896454609860659507485")
const RAY2026_HI_30 = parse(BigInt, "230607361896454609860659507486")
const RAY2026_P = 30
const TIR2026_LB_120 = parse(BigInt, string(
    "230607361896454609860659507485535027597918436770159633845891",
    "238585085722604652798531080245854305543741662285472855001218"
))
const TIR2026_P = 120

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
        if pos[] > n || bytes[pos[]] != 0x22
            error("Expected string quote at $(pos[])")
        end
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
                if esc == 0x22 || esc == 0x5c || esc == 0x2f
                    write(buf, esc)
                elseif esc == 0x6e; write(buf, 0x0a)
                elseif esc == 0x72; write(buf, 0x0d)
                elseif esc == 0x74; write(buf, 0x09)
                else
                    error("Unsupported JSON escape at $(pos[])")
                end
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
            if pos[] <= n && bytes[pos[]] == 0x7d
                pos[] += 1
                return d
            end
            while true
                skip_ws()
                k = parse_str()
                skip_ws()
                if pos[] > n || bytes[pos[]] != 0x3a; error("Expected ':'"); end
                pos[] += 1
                v = parse_val()
                d[k] = v
                skip_ws()
                if pos[] <= n && bytes[pos[]] == 0x2c
                    pos[] += 1
                elseif pos[] <= n && bytes[pos[]] == 0x7d
                    pos[] += 1
                    return d
                else
                    error("Expected ',' or '}' at $(pos[])")
                end
            end
        elseif b == 0x5b
            pos[] += 1
            arr = Any[]
            skip_ws()
            if pos[] <= n && bytes[pos[]] == 0x5d
                pos[] += 1
                return arr
            end
            while true
                push!(arr, parse_val())
                skip_ws()
                if pos[] <= n && bytes[pos[]] == 0x2c
                    pos[] += 1
                elseif pos[] <= n && bytes[pos[]] == 0x5d
                    pos[] += 1
                    return arr
                else
                    error("Expected ',' or ']' at $(pos[])")
                end
            end
        elseif b == 0x22
            return parse_str()
        elseif b == 0x74
            if pos[] + 3 <= n && String(bytes[pos[]:(pos[] + 3)]) == "true"
                pos[] += 4
                return true
            end
            error("Invalid literal at $(pos[])")
        elseif b == 0x66
            if pos[] + 4 <= n && String(bytes[pos[]:(pos[] + 4)]) == "false"
                pos[] += 5
                return false
            end
            error("Invalid literal at $(pos[])")
        elseif b == 0x2d || (b >= 0x30 && b <= 0x39)
            start = pos[]
            if b == 0x2d; pos[] += 1; end
            while pos[] <= n && (bytes[pos[]] >= 0x30 && bytes[pos[]] <= 0x39)
                pos[] += 1
            end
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
        for (k, v) in obj
            reject_json_floats(v, "$path.$k")
        end
    elseif obj isa AbstractVector
        for (i, v) in enumerate(obj)
            reject_json_floats(v, "$path[$i]")
        end
    end
end

function parse_exact_bigint(val, name::String)::BigInt
    if val isa Bool
        error("$name must not be Bool")
    elseif val isa Integer
        return BigInt(val)
    elseif val isa AbstractString
        s = strip(String(val))
        if isempty(s); error("$name is empty"); end
        start_idx = startswith(s, "-") ? 2 : 1
        if start_idx > lastindex(s); error("$name invalid integer string"); end
        for ch in s[start_idx:end]
            if !isdigit(ch); error("$name invalid integer string"); end
        end
        return parse(BigInt, s)
    else
        error("$name invalid type $(typeof(val))")
    end
end

function arb_pi(prec::Int)::Arb
    p = Arb(prec=prec)
    Arblib.const_pi!(p)
    return p
end

function arb_add_error(x::Arb, rad_arb::Arb, prec::Int)::Arb
    r_hi = Arblib.ubound(Arb, abs(rad_arb))
    ball = Arb((-r_hi, r_hi), prec=prec)
    return x + ball
end

function arb_pow_int(base::Arb, e::Int, prec::Int)::Arb
    res = Arb(1, prec=prec)
    b = base
    n = e
    while n > 0
        if (n & 1) == 1
            res = res * b
        end
        b = b * b
        n >>= 1
    end
    return res
end

function arb_neg10_pow(e::Int, prec::Int)::Arb
    return Arb(1, prec=prec) / Arb(BigInt(10)^e, prec=prec)
end

function make_dh_coeffs(prec::Int)::Vector{Arb}
    zero_a = Arb(0, prec=prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    s5 = sqrt(Arb(5, prec=prec))
    kap = (sqrt(Arb(10, prec=prec) - two_a * s5) - two_a) / (s5 - one_a)
    if !(kap > zero_a && kap < one_a)
        error("kappa must lie in (0, 1)")
    end
    # 1-indexed by (n % 5) + 1
    return Arb[zero_a, one_a, kap, -kap, -one_a]
end

function eval_theta_dh_rigorous(x_arb::Arb, c_mod::Vector{Arb}, N_terms::Int, prec::Int)::Arb
    pi5 = arb_pi(prec) / Arb(5, prec=prec)
    c_val = pi5 * x_arb
    s = Arb(0, prec=prec)
    for n in 1:N_terms
        r5 = mod(n, 5)
        if r5 == 0
            continue
        end
        cm = c_mod[r5 + 1]
        s = s + cm * Arb(n, prec=prec) * exp(-c_val * Arb(n * n, prec=prec))
    end
    M = N_terms + 1
    if !(Arb(2, prec=prec) * c_val * Arb(M * M, prec=prec) > Arb(1, prec=prec))
        error("Theta tail monotonicity check 2*c*M^2 > 1 failed")
    end
    tail = (Arb(M, prec=prec) + Arb(1, prec=prec) / (Arb(2, prec=prec) * c_val)) * exp(-c_val * Arb(M * M, prec=prec))
    return arb_add_error(s, tail, prec)
end

function precompute_phi_table(N_q::Int, h_den::Int, N_max::Int, work_dps::Int, prec::Int)
    c_mod = make_dh_coeffs(prec)
    pi5 = arb_pi(prec) / Arb(5, prec=prec)
    h = Arb(1, prec=prec) / Arb(h_den, prec=prec)

    # Pillar 0: Modular functional equation theta_DH(2/3) == (3/2)^(3/2) * theta_DH(3/2)
    x_a = Arb(3, prec=prec) / Arb(2, prec=prec)
    x_inv = Arb(2, prec=prec) / Arb(3, prec=prec)
    N_fe = 95
    th_inv = eval_theta_dh_rigorous(x_inv, c_mod, N_fe, prec)
    th_x = eval_theta_dh_rigorous(x_a, c_mod, N_fe, prec)
    fe_diff = th_inv - (x_a * sqrt(x_a)) * th_x
    if !Arblib.contains_zero(fe_diff)
        error("Pillar 0 modular symmetry check theta_DH(2/3) == (3/2)^(3/2) theta_DH(3/2) failed")
    end
    fe_abs = abs(fe_diff)
    if !(fe_abs < arb_neg10_pow(1200, prec))
        error("Pillar 0 modular symmetry residual >= 10^-1200")
    end

    a_thresh = Arb((work_dps + 40) * 231, prec=prec) / Arb(100, prec=prec)
    phi_tab = Vector{Arb}(undef, N_q + 1)
    two_a = Arb(2, prec=prec)
    three_a = Arb(3, prec=prec)
    four_a = Arb(4, prec=prec)
    eight_a = Arb(8, prec=prec)
    one_a = Arb(1, prec=prec)

    for idx in 0:N_q
        v = Arb(idx, prec=prec) * h
        e3v = exp(three_a * v)
        c_v = pi5 * exp(four_a * v)
        s = Arb(0, prec=prec)
        n_cut = N_max
        for n in 1:N_max
            r5 = mod(n, 5)
            if r5 == 0
                continue
            end
            a = c_v * Arb(n * n, prec=prec)
            if a > a_thresh
                n_cut = n - 1
                break
            end
            s = s + c_mod[r5 + 1] * Arb(n, prec=prec) * exp(-a)
        end
        M = n_cut + 1
        if !(two_a * c_v * Arb(M * M, prec=prec) > one_a)
            error("Theta tail monotonicity failed at node $idx")
        end
        tail = eight_a * e3v * (Arb(M, prec=prec) + one_a / (two_a * c_v)) * exp(-c_v * Arb(M * M, prec=prec))
        phi_tab[idx + 1] = arb_add_error(eight_a * e3v * s, tail, prec)
    end
    return phi_tab, Arblib.ubound(Arb, fe_abs)
end

function poisson_err_bound(t_hi::Arb, x_hi::Arb, y_hi::Arb, N_q::Int, h_den::Int, eta::Arb, d::Int, prec::Int)::Arb
    pi_a = arb_pi(prec)
    pi5 = pi_a / Arb(5, prec=prec)
    h = Arb(1, prec=prec) / Arb(h_den, prec=prec)
    V = Arb(N_q, prec=prec) * h
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    three_a = Arb(3, prec=prec)
    four_a = Arb(4, prec=prec)
    sixteen_a = Arb(16, prec=prec)

    if !(eta > Arb(0, prec=prec) && four_a * eta < pi_a / two_a)
        error("Strip half-width eta must satisfy 0 < eta < pi/8")
    end
    gamma0 = pi5 * cos(four_a * eta)
    if !(Arb(8, prec=prec) * gamma0 > one_a)
        error("Strip theta bound condition 8*gamma0 > 1 failed")
    end
    C_th = one_a + (two_a + one_a / (two_a * gamma0)) * exp(-three_a * gamma0)

    e4 = exp(four_a)
    psi_d2 = sixteen_a * gamma0 * e4 - two_a * t_hi
    psi_d1 = four_a * gamma0 * e4 - two_a * t_hi - (three_a + y_hi + Arb(d, prec=prec))
    if !(psi_d2 > Arb(0, prec=prec) && psi_d1 > Arb(0, prec=prec))
        error("Strip convexity conditions psi''(1) > 0 and psi'(1) > 0 failed")
    end
    psi_1 = gamma0 * e4 - t_hi - (three_a + y_hi + Arb(d, prec=prec))

    one_p_eta_d = arb_pow_int(one_a + eta, d, prec)
    int_0_1 = one_p_eta_d * exp(t_hi + three_a + y_hi - gamma0)
    int_1_inf = one_p_eta_d * exp(-psi_1) / psi_d1
    M_strip = sixteen_a * C_th * exp(x_hi * eta) * (int_0_1 + int_1_inf)

    denom_alias = exp(two_a * pi_a * eta * Arb(h_den, prec=prec)) - one_a
    if !(denom_alias > Arb(0, prec=prec))
        error("Aliasing denominator must be > 0")
    end
    E_alias = two_a * M_strip / denom_alias

    if !(V >= two_a)
        error("Quadrature truncation point V = N_q / h_den must be >= 2")
    end
    C_th_r = one_a + (two_a + one_a / (two_a * pi5)) * exp(-three_a * pi5)
    e4V = exp(four_a * V)
    phi_d2 = sixteen_a * pi5 * e4V - two_a * t_hi
    phi_d1 = four_a * pi5 * e4V - two_a * t_hi * V - (three_a + y_hi + Arb(d, prec=prec))
    if !(phi_d2 > Arb(0, prec=prec) && phi_d1 > Arb(0, prec=prec))
        error("Real tail convexity conditions failed")
    end
    phi_V = pi5 * e4V - t_hi * V * V - (three_a + y_hi + Arb(d, prec=prec)) * V
    r_tail = exp(-phi_d1 * h)
    if !(r_tail < one_a)
        error("Real tail geometric ratio >= 1")
    end
    E_tail = sixteen_a * C_th_r * h * exp(-phi_V) * r_tail / (one_a - r_tail)

    return Arblib.ubound(Arb, E_alias + E_tail)
end

function global_deriv_bound(t_hi::Arb, y_hi::Arb, k::Int, prec::Int)::Arb
    pi5 = arb_pi(prec) / Arb(5, prec=prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    three_a = Arb(3, prec=prec)
    four_a = Arb(4, prec=prec)
    sixteen_a = Arb(16, prec=prec)

    C_th_r = one_a + (two_a + one_a / (two_a * pi5)) * exp(-three_a * pi5)
    e4 = exp(four_a)
    phi_d2 = sixteen_a * pi5 * e4 - two_a * t_hi
    phi_d1 = four_a * pi5 * e4 - two_a * t_hi - (three_a + y_hi + Arb(k, prec=prec))
    if !(phi_d2 > Arb(0, prec=prec) && phi_d1 > Arb(0, prec=prec))
        error("Global derivative bound convexity failed for k=$k")
    end
    phi_1 = pi5 * e4 - t_hi - (three_a + y_hi + Arb(k, prec=prec))
    int_0_1 = exp(t_hi + three_a + y_hi - pi5)
    int_1_inf = exp(-phi_1) / phi_d1
    return Arblib.ubound(Arb, sixteen_a * C_th_r * (int_0_1 + int_1_inf))
end

function eval_H_real_rigorous(t_a::Arb, z_a::Arb, phi_tab::Vector{Arb}, N_q::Int, h_den::Int, eta::Arb, prec::Int)
    h = Arb(1, prec=prec) / Arb(h_den, prec=prec)
    dz = z_a * h
    c1 = cos(dz)
    s1 = sin(dz)
    cn = Arb(1, prec=prec)
    sn = Arb(0, prec=prec)
    H0 = Arb(0, prec=prec)
    H1 = Arb(0, prec=prec)
    H2 = Arb(0, prec=prec)
    H3 = Arb(0, prec=prec)
    two_a = Arb(2, prec=prec)

    for n in 0:N_q
        v = Arb(n, prec=prec) * h
        v2 = v * v
        w = exp(t_a * v2) * phi_tab[n + 1]
        if n == 0
            w = w / two_a
        end
        H0 = H0 + w * cn
        H1 = H1 - w * v * sn
        H2 = H2 - w * v2 * cn
        H3 = H3 + w * v2 * v * sn
        nc = cn * c1 - sn * s1
        ns = sn * c1 + cn * s1
        cn = nc
        sn = ns
    end
    s2h = two_a * h
    t_hi = Arblib.ubound(Arb, t_a)
    x_hi = Arblib.ubound(Arb, abs(z_a))
    y_hi = Arb(0, prec=prec)
    e0 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 0, prec)
    e1 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 1, prec)
    e2 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 2, prec)
    e3 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 3, prec)
    return (
        arb_add_error(H0 * s2h, e0, prec),
        arb_add_error(H1 * s2h, e1, prec),
        arb_add_error(H2 * s2h, e2, prec),
        arb_add_error(H3 * s2h, e3, prec),
    )
end

function eval_H_complex_rigorous(t_a::Arb, x_a::Arb, y_a::Arb, phi_tab::Vector{Arb}, N_q::Int, h_den::Int, eta::Arb, prec::Int)
    h = Arb(1, prec=prec) / Arb(h_den, prec=prec)
    dx = x_a * h
    dy = y_a * h
    c1 = cos(dx); s1 = sin(dx)
    ch1 = cosh(dy); sh1 = sinh(dy)
    cn = Arb(1, prec=prec); sn = Arb(0, prec=prec)
    chn = Arb(1, prec=prec); shn = Arb(0, prec=prec)
    H0r = Arb(0, prec=prec); H0i = Arb(0, prec=prec)
    H1r = Arb(0, prec=prec); H1i = Arb(0, prec=prec)
    H2r = Arb(0, prec=prec); H2i = Arb(0, prec=prec)
    two_a = Arb(2, prec=prec)

    for n in 0:N_q
        v = Arb(n, prec=prec) * h
        v2 = v * v
        w = exp(t_a * v2) * phi_tab[n + 1]
        if n == 0
            w = w / two_a
        end
        cos_r = cn * chn
        cos_i = -sn * shn
        sin_r = sn * chn
        sin_i = cn * shn
        H0r = H0r + w * cos_r
        H0i = H0i + w * cos_i
        H1r = H1r - w * v * sin_r
        H1i = H1i - w * v * sin_i
        H2r = H2r - w * v2 * cos_r
        H2i = H2i - w * v2 * cos_i
        nc = cn * c1 - sn * s1
        ns = sn * c1 + cn * s1
        cn = nc; sn = ns
        nch = chn * ch1 + shn * sh1
        nsh = shn * ch1 + chn * sh1
        chn = nch; shn = nsh
    end
    s2h = two_a * h
    t_hi = Arblib.ubound(Arb, t_a)
    x_hi = Arblib.ubound(Arb, abs(x_a))
    y_hi = Arblib.ubound(Arb, abs(y_a))
    e0 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 0, prec)
    e1 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 1, prec)
    e2 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 2, prec)
    return (
        (arb_add_error(H0r * s2h, e0, prec), arb_add_error(H0i * s2h, e0, prec)),
        (arb_add_error(H1r * s2h, e1, prec), arb_add_error(H1i * s2h, e1, prec)),
        (arb_add_error(H2r * s2h, e2, prec), arb_add_error(H2i * s2h, e2, prec)),
    )
end

function cpx_abs(pair::Tuple{Arb, Arb}, prec::Int)::Arb
    res = Arb(prec=prec)
    Arblib.hypot!(res, pair[1], pair[2])
    return res
end

function verify_certificate_dict(cert::Dict{String, Any}; cached_phi=nothing, verbose::Bool=true)
    reject_json_floats(cert)
    if get(cert, "constant", "") != "C_21c"
        error("Unexpected constant: $(get(cert, "constant", ""))")
    end

    P_dec = Int(parse_exact_bigint(cert["target_decimal_digits"], "target_decimal_digits"))
    if P_dec < 120
        error("target_decimal_digits too small")
    end
    t_lb_int = parse_exact_bigint(cert["t_lb_num_dec"], "t_lb_num_dec")
    t_ub_int = parse_exact_bigint(cert["t_ub_num_dec"], "t_ub_num_dec")
    if !(t_lb_int > 0 && t_lb_int < t_ub_int)
        error("Invalid t_lb_num_dec / t_ub_num_dec ordering")
    end

    tenP_bi = BigInt(10)^P_dec
    if !(t_lb_int * (BigInt(10)^TIR2026_P) > TIR2026_LB_120 * tenP_bi)
        error("t_lb does not strictly beat live main [Tir2026-21c-v2] (120d)")
    end
    if !(t_lb_int * (BigInt(10)^RAY2026_P) > RAY2026_LO_30 * tenP_bi)
        error("t_lb not strictly above [Ray2026f] 30d lower endpoint")
    end
    if !(t_ub_int * (BigInt(10)^RAY2026_P) < RAY2026_HI_30 * tenP_bi)
        error("t_ub does not strictly beat [Ray2026f] 30d upper endpoint")
    end

    ow = cert["off_axis_rouche_witness"]
    off_P = Int(parse_exact_bigint(ow["coord_P"], "coord_P"))
    x_off_int = parse_exact_bigint(ow["x_off_num_dec"], "x_off_num_dec")
    y_off_int = parse_exact_bigint(ow["y_off_num_dec"], "y_off_num_dec")
    rho_exp = Int(parse_exact_bigint(ow["rho_exp_neg10"], "rho_exp_neg10"))
    if off_P < 100 || rho_exp < 100
        error("Invalid off-axis precision/radius exponent")
    end
    if !(y_off_int > 0)
        error("y_off must be strictly positive (open upper half-plane)")
    end

    kw = cert["double_zero_krawczyk_witness"]
    center_P = Int(parse_exact_bigint(kw["center_P"], "center_P"))
    t_c_int = parse_exact_bigint(kw["t_center_num_dec"], "t_center_num_dec")
    z_c_int = parse_exact_bigint(kw["z_center_num_dec"], "z_center_num_dec")
    r_2d_exp = Int(parse_exact_bigint(kw["r_2d_exp_neg10"], "r_2d_exp_neg10"))
    if center_P < P_dec || r_2d_exp < 100
        error("Invalid Krawczyk center_P or r_2d_exp_neg10")
    end

    qp = cert["quadrature_params"]
    eta_num = parse_exact_bigint(qp["strip_eta_num"], "strip_eta_num")
    eta_den = parse_exact_bigint(qp["strip_eta_den"], "strip_eta_den")
    h_den = Int(parse_exact_bigint(qp["quad_h_den"], "quad_h_den"))
    N_q = Int(parse_exact_bigint(qp["quad_N_q"], "quad_N_q"))
    N_max = Int(parse_exact_bigint(qp["theta_N_max"], "theta_N_max"))
    work_dps = Int(parse_exact_bigint(qp["work_dps"], "work_dps"))
    if eta_num <= 0 || eta_den <= 0 || h_den < 50 || N_q < 100 || N_max < 20 || work_dps < P_dec + 150
        error("Invalid quadrature_params")
    end

    prec = (work_dps * 3322) ÷ 1000 + 64
    eta = Arb(eta_num, prec=prec) / Arb(eta_den, prec=prec)

    cache_key = (N_q, h_den, N_max, work_dps, prec)
    if cached_phi !== nothing && cached_phi[1] == cache_key
        phi_tab = cached_phi[2]
        fe_res_ub = cached_phi[3]
    else
        phi_tab, fe_res_ub = precompute_phi_table(N_q, h_den, N_max, work_dps, prec)
    end

    # =========================================================================
    # Pillar 1: 100% UNCONDITIONAL Tier-1 Lower Bound via Rouche's Theorem
    # =========================================================================
    t_lb_arb = Arb(t_lb_int, prec=prec) / Arb(tenP_bi, prec=prec)
    tenO_arb = Arb(BigInt(10)^off_P, prec=prec)
    x_off_arb = Arb(x_off_int, prec=prec) / tenO_arb
    y_off_arb = Arb(y_off_int, prec=prec) / tenO_arb
    rho_arb = arb_neg10_pow(rho_exp, prec)

    if !(y_off_arb - rho_arb > Arb(0, prec=prec))
        error("Rouche closed disk D(z_off, rho) crosses real axis (y_off <= rho)")
    end

    H0_off, H1_off, H2_off = eval_H_complex_rigorous(t_lb_arb, x_off_arb, y_off_arb, phi_tab, N_q, h_den, eta, prec)
    M3_off = global_deriv_bound(Arblib.ubound(Arb, t_lb_arb), Arblib.ubound(Arb, y_off_arb + rho_arb), 3, prec)
    M2_off = Arblib.ubound(Arb, cpx_abs(H2_off, prec) + M3_off * rho_arb)

    rouche_lhs = cpx_abs(H0_off, prec) + (M2_off * rho_arb * rho_arb) / Arb(2, prec=prec)
    rouche_rhs = cpx_abs(H1_off, prec) * rho_arb
    if !(rouche_lhs < rouche_rhs)
        error("Pillar 1 Rouche failed: LHS >= RHS")
    end
    rouche_margin = Arblib.lbound(Arb, rouche_rhs) / Arblib.ubound(Arb, rouche_lhs)

    # =========================================================================
    # Pillar 2: 1,000-Digit 2D Real Krawczyk Double-Zero Enclosure
    # =========================================================================
    max_P = max(P_dec, center_P, r_2d_exp)
    t_lb_s = t_lb_int * (BigInt(10)^(max_P - P_dec))
    t_ub_s = t_ub_int * (BigInt(10)^(max_P - P_dec))
    t_c_s = t_c_int * (BigInt(10)^(max_P - center_P))
    r_2d_s = BigInt(10)^(max_P - r_2d_exp)
    if !(t_lb_s < t_c_s - r_2d_s && t_c_s + r_2d_s < t_ub_s)
        error("Krawczyk box [t_c - r_2d, t_c + r_2d] does not lie strictly inside (t_lb, t_ub)")
    end
    tenC_arb = Arb(BigInt(10)^center_P, prec=prec)
    t_c_arb = Arb(t_c_int, prec=prec) / tenC_arb
    z_c_arb = Arb(z_c_int, prec=prec) / tenC_arb
    r_2d_arb = arb_neg10_pow(r_2d_exp, prec)

    H0_c, H1_c, H2_c, H3_c = eval_H_real_rigorous(t_c_arb, z_c_arb, phi_tab, N_q, h_den, eta, prec)

    det = -H2_c * H2_c + H1_c * H3_c
    if Arblib.contains_zero(det)
        error("Pillar 2 Jacobian determinant contains 0")
    end
    A00 = H2_c / det
    A01 = -H1_c / det
    A10 = H3_c / det
    A11 = -H2_c / det
    r1_norm = Arblib.ubound(Arb, abs(A00) + abs(A01))
    r2_norm = Arblib.ubound(Arb, abs(A10) + abs(A11))
    norm_A_inf = (r1_norm >= r2_norm) ? r1_norm : r2_norm

    t_box_hi = Arblib.ubound(Arb, t_c_arb + r_2d_arb)
    zero_a = Arb(0, prec=prec)
    M3_box = global_deriv_bound(t_box_hi, zero_a, 3, prec)
    M4_box = global_deriv_bound(t_box_hi, zero_a, 4, prec)
    M5_box = global_deriv_bound(t_box_hi, zero_a, 5, prec)

    H2_shift = (M4_box + M3_box) * r_2d_arb
    if !(abs(H2_c) > H2_shift)
        error("Pillar 2 nondegeneracy |H''| > 0 on B_2d failed")
    end
    M2_box = Arblib.ubound(Arb, abs(H2_c) + H2_shift)

    two_a = Arb(2, prec=prec)
    d_row1 = Arblib.ubound(Arb, (M4_box + two_a * M3_box + M2_box) * r_2d_arb)
    d_row2 = Arblib.ubound(Arb, (M5_box + two_a * M4_box + M3_box) * r_2d_arb)
    delta_J = (d_row1 >= d_row2) ? d_row1 : d_row2
    q_2d = Arblib.ubound(Arb, norm_A_inf * delta_J)
    if !(q_2d < Arb(1, prec=prec))
        error("Pillar 2 Krawczyk contraction failed: q_2d >= 1")
    end

    st_t = Arblib.ubound(Arb, abs(A00 * H0_c + A01 * H1_c))
    st_z = Arblib.ubound(Arb, abs(A10 * H0_c + A11 * H1_c))
    step_inf = (st_t >= st_z) ? st_t : st_z
    if !(step_inf + q_2d * r_2d_arb < r_2d_arb)
        error("Pillar 2 Krawczyk self-mapping failed")
    end

    if verbose
        println("  Pillar 0 (theta modular symmetry): |theta_DH(2/3) - (3/2)^(3/2) theta_DH(3/2)| <= $(Arblib.string(fe_res_ub, digits=10)) [PASS]")
        println("  Pillar 1 (UNCONDITIONAL Rouche LB, +$(P_dec - TIR2026_P) digits over live 120d):")
        println("    y_off - rho >= $(Arblib.string(Arblib.lbound(Arb, y_off_arb - rho_arb), digits=10)) > 0, M2_off <= $(Arblib.string(M2_off, digits=10))")
        println("    LHS <= $(Arblib.string(Arblib.ubound(Arb, rouche_lhs), digits=10)) < $(Arblib.string(Arblib.lbound(Arb, rouche_rhs), digits=10)) <= RHS (margin >= $(Arblib.string(Arblib.lbound(Arb, rouche_margin), digits=10))x) [PASS]")
        println("  Pillar 2 (2D Real Krawczyk double zero, +$(P_dec - RAY2026_P) digits over live [Ray2026f] 30d UB):")
        println("    |H''(t_c, z_c)| >= $(Arblib.string(Arblib.lbound(Arb, abs(H2_c)), digits=10)), M3..M5 <= ($(Arblib.string(M3_box, digits=6)), $(Arblib.string(M4_box, digits=6)), $(Arblib.string(M5_box, digits=6)))")
        println("    step_inf <= $(Arblib.string(step_inf, digits=10)), q_2d <= $(Arblib.string(q_2d, digits=10)) < 1, width = $(t_ub_int - t_lb_int) * 10^(-$P_dec) [PASS]")
    end
    return (cache_key, phi_tab, fe_res_ub)
end

function run_negative_controls(base_cert::Dict{String, Any}, cached_phi)
    raw_rejected = false
    try
        parse_strict_json("{\"x\": 1.5}")
    catch
        raw_rejected = true
    end
    if !raw_rejected
        error("Strict raw JSON parser failed to reject float literal!")
    end

    function make_mut(fn)
        c = deepcopy(base_cert)
        fn(c)
        return c
    end

    bad_float = parse(Float64, "1950")
    off_P = Int(parse_exact_bigint(base_cert["off_axis_rouche_witness"]["coord_P"], "coord_P"))
    center_P = Int(parse_exact_bigint(base_cert["double_zero_krawczyk_witness"]["center_P"], "center_P"))

    cases = [
        ("1_json_float_injected", make_mut(c -> c["quadrature_params"]["quad_h_den"] = bad_float)),
        ("2_wrong_constant_id", make_mut(c -> c["constant"] = "C_21b")),
        ("3_t_lb_pushed_to_t_ub", make_mut(c -> begin
            c["t_lb_num_dec"] = c["t_ub_num_dec"]
            c["t_ub_num_dec"] = string(parse(BigInt, c["t_ub_num_dec"]) + BigInt(1))
        end)),
        ("4_rouche_disk_crosses_real_axis", make_mut(c -> c["off_axis_rouche_witness"]["rho_exp_neg10"] = BigInt(490))),
        ("5_perturbed_x_off_fails_rouche", make_mut(c -> c["off_axis_rouche_witness"]["x_off_num_dec"] = string(
            parse(BigInt, c["off_axis_rouche_witness"]["x_off_num_dec"]) + BigInt(10)^(off_P - 530)
        ))),
        ("6_negated_y_off_not_uhp", make_mut(c -> c["off_axis_rouche_witness"]["y_off_num_dec"] = string(
            -parse(BigInt, c["off_axis_rouche_witness"]["y_off_num_dec"])
        ))),
        ("7_inverted_t_bounds", make_mut(c -> begin
            c["t_lb_num_dec"] = base_cert["t_ub_num_dec"]
            c["t_ub_num_dec"] = base_cert["t_lb_num_dec"]
        end)),
        ("8_shifted_krawczyk_t_center", make_mut(c -> c["double_zero_krawczyk_witness"]["t_center_num_dec"] = string(
            parse(BigInt, c["double_zero_krawczyk_witness"]["t_center_num_dec"]) + BigInt(10)^(center_P - 1003)
        ))),
        ("9_krawczyk_box_escapes_t_ub", make_mut(c -> c["double_zero_krawczyk_witness"]["r_2d_exp_neg10"] = BigInt(999))),
        ("10_too_coarse_quad_h_den", make_mut(c -> begin
            c["quadrature_params"]["quad_h_den"] = BigInt(400)
            c["quadrature_params"]["quad_N_q"] = BigInt(860)
        end)),
    ]

    rejected = 0
    for (name, bad) in cases
        try
            verify_certificate_dict(bad; cached_phi=cached_phi, verbose=false)
        catch exc
            rejected += 1
            println("  [NC REJECTED] $name: $exc")
        else
            error("Negative control $name unexpectedly PASSED!")
        end
    end
    if rejected != length(cases)
        error("Expected $(length(cases)) rejected negative controls, got $rejected")
    end
    return rejected, length(cases)
end

function main()
    t0 = time_ns()
    if length(ARGS) < 1
        error("Usage: julia verify_c21c_engine2.jl <cert_c21c.json>")
    end
    cert_path = ARGS[1]
    raw_bytes = read(cert_path)
    nbytes = length(raw_bytes)
    sha256_hex = bytes2hex(sha256(raw_bytes))
    cert = parse_strict_json(String(copy(raw_bytes)))
    println("Strict Zero-Float JSON Parser: PASS (rejects raw float literals, 0 @assert)")
    println("Certificate: $cert_path ($nbytes bytes, SHA-256=$sha256_hex)")

    t_v0 = time_ns()
    cached_phi = verify_certificate_dict(cert; cached_phi=nothing, verbose=true)
    t_v1 = time_ns()

    println("Running 10 planted adversarial negative controls...")
    rej, tot = run_negative_controls(cert, cached_phi)
    t_end = time_ns()

    verify_ms = (t_v1 - t_v0) ÷ 1_000_000
    total_ms = (t_end - t0) ÷ 1_000_000
    println("ENGINE 2 (WSL Julia 1.12.7 + Arblib.jl): PASS | NCs=$rej/$tot REJECTED | verify_ms=$verify_ms | total_ms=$total_ms")
end

main()
