#=
Independent Engine 2 Zero-Float Verifier for C_16a
==================================================
Brezis-Gallouet-Wainger remainder constant on the 2D torus T^2:
  C_16a = max_{delta >= 1} [ 4*pi*Theta(delta) - ln(delta) - ln(1 + ln(delta)) ]

Standalone Julia + Arblib.jl verifier for `cert_c16a.json` (zero code shared with Engine 1!).

Strict Certification Guarantees:
  1. Zero IEEE-754 Float64/Float32 literals or conversions in any mathematical bound or
     verification step (only Arb / BigInt / Int64).
  2. Zero `@assert` macros used for proof obligations (explicit `if !...; error(...); end`).
  3. Strict zero-float JSON parser rejecting any JSON float literal immediately.
  4. Independently verifies ALL 5 unconditional proof pillars on [1, infinity):
       - Pillar 1: Large-delta tail (delta >= D_cut) via 1D Poisson integral test.
       - Pillar 2: Exact rational macro cover of [1, 39/10] union [396/100, D_cut]
                   via strict convexity of U_mu(delta) and midpoint integral bound G_up(mu).
       - Pillar 3: Strict bijection delta'(mu) < 0 and R'(mu) > 0 on [120/1000, 125/1000].
       - Pillar 4: High-precision exact 1D Poisson + alternating Hurwitz zeta enclosure
                   of R(mu_-) < 0 < R(mu_+) and Phi(mu_-) <= C_16a <= Phi(mu_-) + peak_gap.
       - Pillar 5: Exact decimal endpoint certification and strict nesting inside BOTH
                   live main [Tir2026-16a-v2] (120d LB) and [Du2026-16a] (50d UB).
  5. Executes 10 planted adversarial negative controls proving corrupted witnesses are REJECTED.
=#

using Arblib
using SHA

# Live upstream bounds on teorth/optimizationproblems main (5196f843, 2026-12-21):
const DU2026_UB_50 = parse(BigInt, "215622552815421295612277864548108101727619762889531")
const DU2026_P = 50
const TIR2026_LB_120 = parse(BigInt, string(
    "2",
    "15622552815421295612277864548108101727619762889530",
    "56451401990725646762423498786216794921134400995939",
    "25460645412571684020"
))
const TIR2026_UB_120 = TIR2026_LB_120 + BigInt(1)
const TIR2026_P = 120

# Minimal strict zero-float JSON parser (rejects any JSON float literal immediately!)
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
        if b == 0x7b # '{'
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
        elseif b == 0x5b # '['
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
        elseif b == 0x74 # 't' -> true
            if pos[] + 3 <= n && String(bytes[pos[]:(pos[] + 3)]) == "true"
                pos[] += 4
                return true
            end
            error("Invalid literal at $(pos[])")
        elseif b == 0x66 # 'f' -> false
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
        if isempty(s)
            error("$name is empty")
        end
        start_idx = startswith(s, "-") ? 2 : 1
        if start_idx > lastindex(s)
            error("$name invalid integer string")
        end
        for ch in s[start_idx:end]
            if !isdigit(ch)
                error("$name invalid integer string")
            end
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

function arb_hurwitz_zeta(s::Int, a::Arb, prec::Int)::Arb
    res = Arb(prec=prec)
    Arblib.hurwitz_zeta!(res, Arb(s, prec=prec), a)
    return res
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

function eval_F_derivs(lam::Arb, M::Int, K_exp::Int, J_zeta::Int, prec::Int, need_d2::Bool)
    pi_a = arb_pi(prec)
    two_pi = Arb(2, prec=prec) * pi_a
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    three_a = Arb(3, prec=prec)
    sq = sqrt(lam)

    function g_exp_d(s::Arb)
        E = exp(two_pi * s)
        D = E - one_a
        inv_s = one_a / s
        inv_s2 = inv_s * inv_s
        inv_s3 = inv_s2 * inv_s
        inv_D = one_a / D
        inv_D2 = inv_D * inv_D
        g0 = two_pi * inv_s * inv_D
        h1 = pi_a * inv_s3 * inv_D + two_a * pi_a * pi_a * E * inv_s2 * inv_D2
        if !need_d2
            return g0, h1, Arb(0, prec=prec)
        end
        inv_s4 = inv_s3 * inv_s
        inv_D3 = inv_D2 * inv_D
        h1_p = (-three_a * pi_a * inv_s4 * inv_D
                - Arb(6, prec=prec) * pi_a * pi_a * inv_s3 * E * inv_D2
                - Arb(4, prec=prec) * pi_a * pi_a * pi_a * inv_s2 * E * (E + one_a) * inv_D3)
        h2 = h1_p * (inv_s / two_a)
        return g0, h1, h2
    end

    g0_exp, h1_0_exp, h2_0_exp = g_exp_d(sq)
    F0 = (pi_a * pi_a) / three_a + one_a / lam - (pi_a / sq + g0_exp)
    F1 = (pi_a / (two_a * sq * lam) + h1_0_exp) - one_a / (lam * lam)
    F2 = need_d2 ? (-three_a * pi_a / (Arb(4, prec=prec) * sq * lam * lam) + h2_0_exp + two_a / (lam * lam * lam)) : Arb(0, prec=prec)

    e0 = Arb(0, prec=prec)
    e1 = Arb(0, prec=prec)
    e2 = Arb(0, prec=prec)
    for x in 1:K_exp
        xa = Arb(x, prec=prec)
        r2 = xa * xa + lam
        sx = sqrt(r2)
        g_x = two_pi / (xa * (exp(two_pi * xa) - one_a))
        g_sx, h1_sx, h2_sx = g_exp_d(sx)
        e0 = e0 + (g_x - g_sx)
        e1 = e1 + h1_sx
        if need_d2
            e2 = e2 + h2_sx
        end
    end

    geom = exp(-(two_pi * Arb(K_exp + 1, prec=prec))) / (one_a - exp(-two_pi))
    Ka = Arb(K_exp, prec=prec)
    Ka2 = Ka * Ka
    Ka3 = Ka2 * Ka
    e0 = arb_add_error(e0, (Arb(4, prec=prec) * pi_a / Ka) * geom, prec)
    e1 = arb_add_error(e1, (two_a * pi_a / Ka3 + Arb(8, prec=prec) * pi_a * pi_a / Ka2) * geom, prec)
    if need_d2
        Ka4 = Ka2 * Ka2
        Ka5 = Ka4 * Ka
        t2 = (three_a * pi_a / Ka5 + Arb(12, prec=prec) * pi_a * pi_a / Ka4 + Arb(16, prec=prec) * pi_a * pi_a * pi_a / Ka3) * geom
        e2 = arb_add_error(e2, t2, prec)
    end

    a0 = Arb(0, prec=prec)
    a1 = Arb(0, prec=prec)
    a2 = Arb(0, prec=prec)
    for x in 1:(M - 1)
        xa = Arb(x, prec=prec)
        r2 = xa * xa + lam
        sx = sqrt(r2)
        a0 = a0 + (one_a / xa - one_a / sx)
        a1 = a1 + one_a / (r2 * sx)
        if need_d2
            a2 = a2 + one_a / (r2 * r2 * sx)
        end
    end
    a0 = two_pi * a0
    a1 = pi_a * a1
    if need_d2
        a2 = (-three_a * pi_a / two_a) * a2
    end

    if !(three_a * lam < Arb(M * M, prec=prec))
        error("Alternating Hurwitz zeta condition 3*lam < M^2 failed")
    end

    M_arb = Arb(M, prec=prec)
    z0 = Arb(0, prec=prec)
    z1 = Arb(0, prec=prec)
    z2 = Arb(0, prec=prec)

    if !need_d2
        c_prev = one_a
        lam_prev = one_a
        for m in 1:J_zeta
            zm = arb_hurwitz_zeta(2 * m + 1, M_arb, prec)
            k = m - 1
            t1 = Arb(2 * k + 1, prec=prec) * c_prev * lam_prev * zm
            z1 = iseven(k) ? (z1 + t1) : (z1 - t1)
            c_m = c_prev * Arb(2 * m - 1, prec=prec) / Arb(2 * m, prec=prec)
            lam_m = lam_prev * lam
            t0 = c_m * lam_m * zm
            z0 = isodd(m) ? (z0 + t0) : (z0 - t0)
            c_prev = c_m
            lam_prev = lam_m
        end
        zm_next = arb_hurwitz_zeta(2 * J_zeta + 3, M_arb, prec)
        r1 = Arb(2 * J_zeta + 1, prec=prec) * c_prev * lam_prev * zm_next
        r0 = (c_prev * Arb(2 * J_zeta + 1, prec=prec) / Arb(2 * J_zeta + 2, prec=prec)) * (lam_prev * lam) * zm_next
        z0 = two_pi * arb_add_error(z0, r0, prec)
        z1 = pi_a * arb_add_error(z1, r1, prec)
        return F0 + a0 + z0 + two_a * e0, F1 + a1 + z1 + two_a * e1, Arb(0, prec=prec)
    end

    zetas = Vector{Arb}(undef, J_zeta + 2)
    for m in 1:(J_zeta + 2)
        zetas[m] = arb_hurwitz_zeta(2 * m + 1, M_arb, prec)
    end
    c_arr = Vector{Arb}(undef, J_zeta + 3)
    lam_arr = Vector{Arb}(undef, J_zeta + 3)
    c_arr[1] = one_a
    lam_arr[1] = one_a
    for m in 1:(J_zeta + 2)
        c_arr[m + 1] = c_arr[m] * Arb(2 * m - 1, prec=prec) / Arb(2 * m, prec=prec)
        lam_arr[m + 1] = lam_arr[m] * lam
    end
    for m in 1:J_zeta
        t = c_arr[m + 1] * lam_arr[m + 1] * zetas[m]
        z0 = isodd(m) ? (z0 + t) : (z0 - t)
    end
    z0 = two_pi * arb_add_error(z0, c_arr[J_zeta + 2] * lam_arr[J_zeta + 2] * zetas[J_zeta + 1], prec)

    for k in 0:(J_zeta - 1)
        t = Arb(2 * k + 1, prec=prec) * c_arr[k + 1] * lam_arr[k + 1] * zetas[k + 1]
        z1 = iseven(k) ? (z1 + t) : (z1 - t)
    end
    z1 = pi_a * arb_add_error(z1, Arb(2 * J_zeta + 1, prec=prec) * c_arr[J_zeta + 1] * lam_arr[J_zeta + 1] * zetas[J_zeta + 1], prec)

    for j in 0:(J_zeta - 2)
        t = Arb((2 * j + 1) * (2 * j + 3), prec=prec) * c_arr[j + 1] * lam_arr[j + 1] * zetas[j + 2]
        z2 = iseven(j) ? (z2 + t) : (z2 - t)
    end
    jn = J_zeta - 1
    r2 = Arb((2 * jn + 1) * (2 * jn + 3), prec=prec) * c_arr[jn + 1] * lam_arr[jn + 1] * zetas[jn + 2]
    z2 = (-pi_a / two_a) * arb_add_error(z2, r2, prec)
    return F0 + a0 + z0 + two_a * e0, F1 + a1 + z1 + two_a * e1, F2 + a2 + z2 + two_a * e2
end

function eval_Phi_R_delta(mu::Arb, M::Int, K_exp::Int, J_zeta::Int, prec::Int, need_d2::Bool)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    pi_a = arb_pi(prec)
    lam = one_a / mu
    F, Fp, Fpp = eval_F_derivs(lam, M, K_exp, J_zeta, prec, need_d2)
    S0 = F
    S2 = lam * lam * Fp
    S1 = S0 - lam * Fp
    if !(S1 > Arb(0, prec=prec) && S2 > Arb(0, prec=prec))
        error("S1, S2 must be strictly positive")
    end
    delta = S2 / S1
    if !(delta > one_a)
        error("delta must exceed 1")
    end
    ln_d = log(delta)
    Phi = (S0 * S0) / (pi_a * S1) - ln_d - log(one_a + ln_d)
    R = (mu / pi_a) * S0 - (one_a / delta) * (one_a + one_a / (one_a + ln_d))
    if !need_d2
        return Phi, R, delta, Arb(0, prec=prec), Arb(0, prec=prec)
    end
    lam2 = lam * lam
    lam3 = lam2 * lam
    lam4 = lam2 * lam2
    S2p = -two_a * lam3 * Fp - lam4 * Fpp
    S1p = -two_a * S2 - mu * S2p
    delta_p = (S2p * S1 - S2 * S1p) / (S1 * S1)
    g_p = -(one_a / (delta * delta)) * (one_a + (two_a + ln_d) / ((one_a + ln_d) * (one_a + ln_d)))
    R_p = S1 / pi_a - g_p * delta_p
    return Phi, R, delta, delta_p, R_p
end

function eval_G_convex_upper(mu::Arb, M_alg::Int, K_exp::Int, prec::Int)::Arb
    pi_a = arb_pi(prec)
    two_pi = Arb(2, prec=prec) * pi_a
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    lam = one_a / mu
    sq = sqrt(lam)
    E0 = exp(two_pi * sq)
    F0 = (pi_a * pi_a) / Arb(3, prec=prec) + one_a / lam - (pi_a / sq + two_pi / (sq * (E0 - one_a)))

    e0 = Arb(0, prec=prec)
    for x in 1:K_exp
        xa = Arb(x, prec=prec)
        sx = sqrt(xa * xa + lam)
        e0 = e0 + two_pi / (xa * (exp(two_pi * xa) - one_a)) - two_pi / (sx * (exp(two_pi * sx) - one_a))
    end
    geom = exp(-(two_pi * Arb(K_exp + 1, prec=prec))) / (one_a - exp(-two_pi))
    e0 = arb_add_error(e0, (Arb(4, prec=prec) * pi_a / Arb(K_exp, prec=prec)) * geom, prec)

    a0 = Arb(0, prec=prec)
    for x in 1:(M_alg - 1)
        xa = Arb(x, prec=prec)
        a0 = a0 + (one_a / xa - one_a / sqrt(xa * xa + lam))
    end
    c_mid = Arb(2 * M_alg - 1, prec=prec) / two_a
    tail_upper = log((c_mid + sqrt(c_mid * c_mid + lam)) / (two_a * c_mid))
    return F0 + two_pi * (a0 + tail_upper) + two_a * e0
end

function verify_macro_chain(intervals, start_n::BigInt, start_d::BigInt, end_n::BigInt, end_d::BigInt,
                            M_alg::Int, K_exp::Int, threshold_arb::Arb, prec::Int, label::String)::Arb
    if !(intervals isa AbstractVector) || isempty(intervals)
        error("$label macro cover is empty")
    end
    pi_a = arb_pi(prec)
    one_a = Arb(1, prec=prec)
    cur_n, cur_d = start_n, start_d
    worst_u = Arb(-1000, prec=prec)
    for (idx, entry) in enumerate(intervals)
        if !(entry isa AbstractVector) || length(entry) != 6
            error("$label[$idx] must have 6 exact integers")
        end
        an = parse_exact_bigint(entry[1], "$label[$idx].an")
        ad = parse_exact_bigint(entry[2], "$label[$idx].ad")
        bn = parse_exact_bigint(entry[3], "$label[$idx].bn")
        bd = parse_exact_bigint(entry[4], "$label[$idx].bd")
        mn = parse_exact_bigint(entry[5], "$label[$idx].mn")
        md = parse_exact_bigint(entry[6], "$label[$idx].md")
        if ad <= 0 || bd <= 0 || mn <= 0 || md <= 0 || an <= 0 || bn <= 0
            error("$label[$idx] non-positive rational entry")
        end
        if an * cur_d != cur_n * ad
            error("$label[$idx] contiguity break: expected $cur_n/$cur_d, got $an/$ad")
        end
        if !(an * bd < bn * ad)
            error("$label[$idx] requires a < b")
        end
        a_arb = Arb(an, prec=prec) / Arb(ad, prec=prec)
        b_arb = Arb(bn, prec=prec) / Arb(bd, prec=prec)
        mu_arb = Arb(mn, prec=prec) / Arb(md, prec=prec)
        Gu = eval_G_convex_upper(mu_arb, M_alg, K_exp, prec)
        for pt in (a_arb, b_arb)
            ln_d = log(pt)
            val = ((one_a + mu_arb * pt) / pi_a) * Gu - ln_d - log(one_a + ln_d)
            if !(val < threshold_arb)
                error("$label[$idx] upper bound failed: U_mu >= threshold")
            end
            uv = Arblib.ubound(Arb, val)
            if uv > worst_u
                worst_u = uv
            end
        end
        cur_n, cur_d = bn, bd
    end
    if cur_n * end_d != end_n * cur_d
        error("$label cover ends at $cur_n/$cur_d, expected $end_n/$end_d")
    end
    return worst_u
end

function verify_cert_dict(cert::AbstractDict, hp_cache::Dict)
    reject_json_floats(cert)
    if get(cert, "constant", "") != "C_16a"
        error("constant field must be C_16a")
    end
    if get(cert, "unconditional", false) !== true
        error("unconditional flag must be true")
    end

    scale_bits = Int(parse_exact_bigint(cert["scale_bits"], "scale_bits"))
    mu_lo_num = parse_exact_bigint(cert["mu_lo_num"], "mu_lo_num")
    mu_hi_num = parse_exact_bigint(cert["mu_hi_num"], "mu_hi_num")
    mu_mono_lo_n = parse_exact_bigint(cert["mu_mono_lo_num"], "mu_mono_lo_num")
    mu_mono_lo_d = parse_exact_bigint(cert["mu_mono_lo_den"], "mu_mono_lo_den")
    mu_mono_hi_n = parse_exact_bigint(cert["mu_mono_hi_num"], "mu_mono_hi_num")
    mu_mono_hi_d = parse_exact_bigint(cert["mu_mono_hi_den"], "mu_mono_hi_den")
    N_mono = Int(parse_exact_bigint(cert["mono_subintervals"], "mono_subintervals"))
    mono_M = Int(parse_exact_bigint(cert["mono_M"], "mono_M"))
    mono_K_exp = Int(parse_exact_bigint(cert["mono_K_exp"], "mono_K_exp"))
    mono_J_zeta = Int(parse_exact_bigint(cert["mono_J_zeta"], "mono_J_zeta"))
    pk_d_lo_n = parse_exact_bigint(cert["peak_delta_lo_num"], "peak_delta_lo_num")
    pk_d_lo_d = parse_exact_bigint(cert["peak_delta_lo_den"], "peak_delta_lo_den")
    pk_d_hi_n = parse_exact_bigint(cert["peak_delta_hi_num"], "peak_delta_hi_num")
    pk_d_hi_d = parse_exact_bigint(cert["peak_delta_hi_den"], "peak_delta_hi_den")
    D_cut = parse_exact_bigint(cert["tail_delta_cut"], "tail_delta_cut")
    K0 = Int(parse_exact_bigint(cert["tail_K0"], "tail_K0"))
    macro_M_alg = Int(parse_exact_bigint(cert["macro_M_alg"], "macro_M_alg"))
    macro_K_exp = Int(parse_exact_bigint(cert["macro_K_exp"], "macro_K_exp"))
    hp_M = Int(parse_exact_bigint(cert["hp_M"], "hp_M"))
    hp_K_exp = Int(parse_exact_bigint(cert["hp_K_exp"], "hp_K_exp"))
    hp_J_zeta = Int(parse_exact_bigint(cert["hp_J_zeta"], "hp_J_zeta"))
    P = Int(parse_exact_bigint(cert["decimal_places"], "decimal_places"))
    lo_int = parse_exact_bigint(cert["lo_num_dec"], "lo_num_dec")
    hi_int = parse_exact_bigint(cert["hi_num_dec"], "hi_num_dec")

    if scale_bits < 100 || N_mono < 1 || D_cut < 100 || K0 < 1 || macro_M_alg < 4 || macro_K_exp < 4
        error("Invalid structural parameters")
    end
    if hp_M < 10 || hp_K_exp < 10 || hp_J_zeta < 10 || P < 120
        error("Invalid high-precision parameters")
    end
    if !(mu_mono_lo_n > 0 && mu_mono_lo_d > 0 && mu_mono_hi_n > 0 && mu_mono_hi_d > 0)
        error("Invalid monotonicity bracket")
    end
    if !(mu_mono_lo_n * mu_mono_hi_d < mu_mono_hi_n * mu_mono_lo_d)
        error("Require mu_mono_lo < mu_mono_hi")
    end
    if !(pk_d_lo_n > pk_d_lo_d && pk_d_lo_d > 0 && pk_d_hi_d > 0)
        error("Require peak_delta_lo > 1")
    end
    if !(pk_d_lo_n * pk_d_hi_d < pk_d_hi_n * pk_d_lo_d)
        error("Require peak_delta_lo < peak_delta_hi")
    end
    if !(pk_d_hi_n < D_cut * pk_d_hi_d)
        error("Require peak_delta_hi < tail_delta_cut")
    end
    if !(mu_lo_num > 0 && mu_lo_num < mu_hi_num)
        error("Require 0 < mu_lo_num < mu_hi_num")
    end
    pow2B = BigInt(1) << scale_bits
    if !(mu_mono_lo_n * pow2B < mu_lo_num * mu_mono_lo_d)
        error("mu_- must lie strictly above mu_mono_lo")
    end
    if !(mu_hi_num * mu_mono_hi_d < mu_mono_hi_n * pow2B)
        error("mu_+ must lie strictly below mu_mono_hi")
    end
    if !(lo_int > 0 && lo_int < hi_int)
        error("Require 0 < lo_num_dec < hi_num_dec")
    end

    tir_scale = BigInt(10)^(P - TIR2026_P)
    du_scale = BigInt(10)^(P - DU2026_P)
    if !(lo_int > TIR2026_LB_120 * tir_scale)
        error("Does NOT strictly beat [Tir2026-16a-v2] 120-digit LB")
    end
    if !(hi_int < DU2026_UB_50 * du_scale)
        error("Does NOT strictly beat [Du2026-16a] 50-digit UB")
    end
    if !(hi_int < TIR2026_UB_120 * tir_scale)
        error("Does NOT strictly nest inside [Tir2026-16a-v2] 120-digit UB")
    end

    # PILLAR 1: Large-delta tail (delta >= D_cut)
    prec_lo = 256
    pi_lo = arb_pi(prec_lo)
    one_lo = Arb(1, prec=prec_lo)
    two_lo = Arb(2, prec=prec_lo)
    claimed_lo_lp = Arb(lo_int, prec=prec_lo) / arb_pow_int(Arb(10, prec=prec_lo), P, prec_lo)
    t0 = log(Arb(D_cut, prec=prec_lo))
    if !(t0 > exp(one_lo))
        error("Require ln(tail_delta_cut) > e")
    end
    lam0 = Arb(D_cut, prec=prec_lo) * t0
    if !(lam0 > one_lo)
        error("Require lam0 > 1")
    end
    C_exp_over_pi = Arb(4, prec=prec_lo) / ((exp(two_lo * pi_lo) - one_lo) * (one_lo - exp(-two_lo * pi_lo)))
    # Strict convexity of f_lam(t) = 1/t - 1/sqrt(t^2+lam) on (0, inf):
    # sum_{x >= K0} f_lam(x) < int_{K0 - 1/2}^inf f_lam(t) dt, and sum_{x=1}^{K0-1} f_lam(x) < H_{K0-1}.
    H_prev = Arb(0, prec=prec_lo)
    for k in 1:(K0 - 1)
        H_prev = H_prev + one_lo / Arb(k, prec=prec_lo)
    end
    c_mid = Arb(2 * K0 - 1, prec=prec_lo) / two_lo
    tail_log_corr = log(sqrt(one_lo + (c_mid * c_mid) / lam0) + c_mid / sqrt(lam0))
    C_tail = pi_lo / Arb(3, prec=prec_lo) + C_exp_over_pi + two_lo * (H_prev - log(two_lo * c_mid) + tail_log_corr)
    if !(C_tail > Arb(0, prec=prec_lo))
        error("Require C_tail > 0")
    end
    U_tail_ub = one_lo + log(t0) / t0 + (one_lo + one_lo / t0) * C_tail
    if !(U_tail_ub < claimed_lo_lp)
        error("Large-delta tail bound failed")
    end

    # PILLAR 2: Macro cover of [1, peak_delta_lo] U [peak_delta_hi, D_cut]
    worst_left = verify_macro_chain(
        cert["macro_left_intervals"], BigInt(1), BigInt(1), pk_d_lo_n, pk_d_lo_d,
        macro_M_alg, macro_K_exp, claimed_lo_lp, prec_lo, "macro_left"
    )
    worst_right = verify_macro_chain(
        cert["macro_right_intervals"], pk_d_hi_n, pk_d_hi_d, D_cut, BigInt(1),
        macro_M_alg, macro_K_exp, claimed_lo_lp, prec_lo, "macro_right"
    )

    # PILLAR 3: Monotonicity on [mu_mono_lo, mu_mono_hi]
    mu_a = Arb(mu_mono_lo_n, prec=prec_lo) / Arb(mu_mono_lo_d, prec=prec_lo)
    mu_b = Arb(mu_mono_hi_n, prec=prec_lo) / Arb(mu_mono_hi_d, prec=prec_lo)
    _, _, d_at_max, _, _ = eval_Phi_R_delta(mu_b, mono_M, mono_K_exp, mono_J_zeta, prec_lo, false)
    _, _, d_at_min, _, _ = eval_Phi_R_delta(mu_a, mono_M, mono_K_exp, mono_J_zeta, prec_lo, false)
    if !(d_at_max < Arb(pk_d_lo_n, prec=prec_lo) / Arb(pk_d_lo_d, prec=prec_lo))
        error("delta(mu_mono_hi) >= peak_delta_lo")
    end
    if !(d_at_min > Arb(pk_d_hi_n, prec=prec_lo) / Arb(pk_d_hi_d, prec=prec_lo))
        error("delta(mu_mono_lo) <= peak_delta_hi")
    end

    D_max = Arb(0, prec=prec_lo)
    min_Rp = Arb(1000, prec=prec_lo)
    span = mu_b - mu_a
    for i in 0:(N_mono - 1)
        x0 = mu_a + span * Arb(i, prec=prec_lo) / Arb(N_mono, prec=prec_lo)
        x1 = mu_a + span * Arb(i + 1, prec=prec_lo) / Arb(N_mono, prec=prec_lo)
        iv = Arb((x0, x1), prec=prec_lo)
        _, _, _, dp_iv, Rp_iv = eval_Phi_R_delta(iv, mono_M, mono_K_exp, mono_J_zeta, prec_lo, true)
        if !(dp_iv < Arb(0, prec=prec_lo))
            error("Monotonicity delta'(mu) < 0 failed on subinterval $i")
        end
        if !(Rp_iv > Arb(0, prec=prec_lo))
            error("Monotonicity R'(mu) > 0 failed on subinterval $i")
        end
        u_neg_dp = Arblib.ubound(Arb, -dp_iv)
        if u_neg_dp > D_max
            D_max = u_neg_dp
        end
        l_Rp = Arblib.lbound(Arb, Rp_iv)
        if l_Rp < min_Rp
            min_Rp = l_Rp
        end
    end

    D_max_int = BigInt(1)
    while !(D_max < Arb(D_max_int, prec=prec_lo))
        D_max_int += BigInt(1)
    end

    # PILLAR 4: High-precision peak bracketing at mu_- and mu_+
    prec_hp = max((P * 335) ÷ 100 + 512, scale_bits * 2 + 512)
    hp_key = (prec_hp, scale_bits, mu_lo_num, mu_hi_num, hp_M, hp_K_exp, hp_J_zeta)
    if haskey(hp_cache, hp_key)
        Phi_lo, R_lo, R_hi = hp_cache[hp_key]
    else
        mu_lo = Arb(mu_lo_num, prec=prec_hp)
        Arblib.mul_2exp!(mu_lo, mu_lo, -scale_bits)
        mu_hi = Arb(mu_hi_num, prec=prec_hp)
        Arblib.mul_2exp!(mu_hi, mu_hi, -scale_bits)
        Phi_lo, R_lo, _, _, _ = eval_Phi_R_delta(mu_lo, hp_M, hp_K_exp, hp_J_zeta, prec_hp, false)
        _, R_hi, _, _, _ = eval_Phi_R_delta(mu_hi, hp_M, hp_K_exp, hp_J_zeta, prec_hp, false)
        hp_cache[hp_key] = (Phi_lo, R_lo, R_hi)
    end

    zero_hp = Arb(0, prec=prec_hp)
    if !(R_lo < zero_hp)
        error("Sign check R(mu_-) < 0 failed")
    end
    if !(R_hi > zero_hp)
        error("Sign check R(mu_+) > 0 failed")
    end

    width_mu = Arb(mu_hi_num - mu_lo_num, prec=prec_hp)
    Arblib.mul_2exp!(width_mu, width_mu, -scale_bits)
    peak_gap = width_mu * (-R_lo) * Arb(D_max_int, prec=prec_hp)
    C_lo = Phi_lo
    C_hi = Phi_lo + peak_gap

    # PILLAR 5: Exact decimal endpoints strictly bracket [C_lo, C_hi]
    tenP = arb_pow_int(Arb(10, prec=prec_hp), P, prec_hp)
    claimed_lo = Arb(lo_int, prec=prec_hp) / tenP
    claimed_hi = Arb(hi_int, prec=prec_hp) / tenP
    if !(claimed_lo < C_lo)
        error("Claimed lower bound NOT strictly below certified Phi(mu_-)")
    end
    if !(C_hi < claimed_hi)
        error("Claimed upper bound NOT strictly above certified Phi(mu_-) + peak_gap")
    end

    lo_s = string(lo_int)
    hi_s = string(hi_int)
    shared = 0
    while shared < length(lo_s) && lo_s[shared + 1] == hi_s[shared + 1]
        shared += 1
    end

    return Dict(
        "U_tail_ub" => Arblib.ubound(Arb, U_tail_ub),
        "worst_left" => worst_left,
        "worst_right" => worst_right,
        "D_max" => D_max,
        "min_Rp" => min_Rp,
        "R_lo" => R_lo,
        "R_hi" => R_hi,
        "peak_gap" => Arblib.ubound(Arb, peak_gap),
        "shared_total_digits" => shared,
        "shared_fractional_digits" => shared - 1,
        "width_int" => hi_int - lo_int,
        "P" => P,
        "n_left" => length(cert["macro_left_intervals"]),
        "n_right" => length(cert["macro_right_intervals"]),
    )
end

function run_negative_controls(cert::AbstractDict, hp_cache::Dict)
    controls = Tuple{String, Function}[]

    push!(controls, ("1_json_float_injected", () -> begin
        # Verify strict JSON parser itself rejects floats AND verify_cert_dict rejects AbstractFloat
        c = deepcopy(cert)
        c["hp_M"] = parse(Float64, "300.0")
        verify_cert_dict(c, hp_cache)
    end))
    push!(controls, ("2_wrong_constant_id", () -> begin
        c = deepcopy(cert)
        c["constant"] = "C_17a"
        verify_cert_dict(c, hp_cache)
    end))
    push!(controls, ("3_tightened_lo_past_C_lo", () -> begin
        c = deepcopy(cert)
        w = parse_exact_bigint(c["width_num_dec"], "w")
        c["lo_num_dec"] = string(parse_exact_bigint(c["lo_num_dec"], "lo") + (w ÷ 2) + BigInt(1))
        verify_cert_dict(c, hp_cache)
    end))
    push!(controls, ("4_tightened_hi_past_C_hi", () -> begin
        c = deepcopy(cert)
        w = parse_exact_bigint(c["width_num_dec"], "w")
        c["hi_num_dec"] = string(parse_exact_bigint(c["hi_num_dec"], "hi") - (w ÷ 2) - BigInt(1))
        verify_cert_dict(c, hp_cache)
    end))
    push!(controls, ("5_inverted_bounds", () -> begin
        c = deepcopy(cert)
        c["lo_num_dec"] = cert["hi_num_dec"]
        c["hi_num_dec"] = cert["lo_num_dec"]
        verify_cert_dict(c, hp_cache)
    end))
    push!(controls, ("6_shifted_mu_lo_past_root", () -> begin
        c = deepcopy(cert)
        hi_v = parse_exact_bigint(cert["mu_hi_num"], "hi")
        c["mu_lo_num"] = string(hi_v)
        c["mu_hi_num"] = string(hi_v + BigInt(1))
        verify_cert_dict(c, hp_cache)
    end))
    push!(controls, ("7_mu_hi_not_above_mu_lo", () -> begin
        c = deepcopy(cert)
        c["mu_hi_num"] = cert["mu_lo_num"]
        verify_cert_dict(c, hp_cache)
    end))
    push!(controls, ("8_macro_gap_introduced", () -> begin
        c = deepcopy(cert)
        c["macro_left_intervals"][1][3] = parse_exact_bigint(c["macro_left_intervals"][1][3], "bn") - BigInt(1)
        verify_cert_dict(c, hp_cache)
    end))
    push!(controls, ("9_corrupted_macro_mu_near_peak", () -> begin
        c = deepcopy(cert)
        c["macro_left_intervals"][end][5] = parse_exact_bigint(c["macro_left_intervals"][end][5], "mn") * BigInt(10)
        verify_cert_dict(c, hp_cache)
    end))
    push!(controls, ("10_tail_delta_cut_too_small", () -> begin
        c = deepcopy(cert)
        c["tail_delta_cut"] = BigInt(100)
        verify_cert_dict(c, hp_cache)
    end))

    # Bonus check: verify parse_strict_json itself rejects raw JSON float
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
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "cert_c16a.json")
    raw_bytes = read(cert_path)
    nbytes = length(raw_bytes)
    sha = bytes2hex(sha256(raw_bytes))
    cert = parse_strict_json(String(raw_bytes))
    println("[CERT LOAD] $cert_path ($nbytes bytes, SHA-256=$sha)")

    hp_cache = Dict()
    tv0 = time_ns()
    res = verify_cert_dict(cert, hp_cache)
    tv_ms = (time_ns() - tv0) ÷ 1_000_000
    println("[ENGINE 2 JULIA ARBLIB VERIFY] PASS in $(tv_ms) ms")
    println("  Pillar 1 (tail delta >= D_cut):   U_tail_ub <= $(res["U_tail_ub"]) < claimed_lo")
    println("  Pillar 2 (macro cover $(res["n_left"])+$(res["n_right"]) ivs): worst_left <= $(res["worst_left"]), worst_right <= $(res["worst_right"])")
    println("  Pillar 3 (monotonicity):          D_max <= $(res["D_max"]), min R' >= $(res["min_Rp"]) > 0")
    println("  Pillar 4 (peak bracket):          R(mu_-) = $(res["R_lo"]) < 0 < R(mu_+) = $(res["R_hi"])")
    println("                                    peak_gap <= $(res["peak_gap"])")
    println("  Pillar 5 (certified enclosure):   $(res["shared_fractional_digits"]) shared fractional digits ($(res["shared_total_digits"]) total), width = $(res["width_int"]) * 10^(-$(res["P"]))")
    println("  Strict two-sided nesting inside live main ([Tir2026-16a-v2] 120d LB & [Du2026-16a] 50d UB): PASS")

    println("\n[ADVERSARIAL NEGATIVE CONTROLS]")
    n_pass, n_tot = run_negative_controls(cert, hp_cache)
    total_ms = (time_ns() - t0) ÷ 1_000_000
    println("\n[SUMMARY] ENGINE 2 (Julia Arblib.jl) PASS | neg_controls=$n_pass/$n_tot | total=$(total_ms) ms | sha256=$sha")
end

main()
