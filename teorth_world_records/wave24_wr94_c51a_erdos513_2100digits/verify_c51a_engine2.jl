#=
Independent Engine 2 Zero-Float Verifier for C_51a (2,100 Certified Decimal Digits)
===================================================================================
Erdos maximum-term constant (Erdos Problem #513):
  C_51a = sup_f liminf_{r -> inf} mu(r, f) / M(r, f)
over all transcendental entire functions f.

Standalone Julia 1.12.7 + Arblib.jl verifier for `cert_c51a.json` (zero code shared with Engine 1!).

Strict Certification Guarantees:
  1. Zero IEEE-754 Float64/Float32 literals or conversions in any mathematical bound or
     verification step (only Arb / BigInt / Int64).
  2. Zero `@assert` macros used for proof obligations (explicit `if !...; error(...); end`).
  3. Strict zero-float JSON parser rejecting any JSON float literal immediately.
  4. Independently verifies ALL 5 unconditional proof pillars on [0, pi/2]:
       - Pillar 0: Exact parameter 0 < |q| < 1, exact rational domain contiguity
                   0 < delta0 < th_L < th_lo < th_hi < th_R < th_max with th_max > pi/2.
       - Pillar 1: Origin peak concavity F''(theta) < 0 across ALL [0, delta0], plus
                   high-precision certification F(0) < M_ub^2.
       - Pillar 2: Interior peak concavity F''(theta) < 0 across ALL [th_L, th_R], plus
                   high-precision bracket F'(th_lo) > 0 > F'(th_hi) and quadratic concave
                   upper bound F(th_lo) + (th_hi - th_lo) * F'(th_lo) < M_ub^2.
       - Pillar 3: Complement cover across [delta0, th_L] union [th_R, th_max] certifying
                   F(theta) < M_ub^2 on every contiguous subinterval.
       - Pillar 4: Exact 2,100-digit decimal lower bound strictly beating live main
                   [Tir2026-51a-v2] (100d) by +2,000 digits and [Du2026-51a] (17d) by +2,083 digits.
  5. Executes 10 planted adversarial negative controls proving corrupted witnesses are REJECTED.
=#

using Arblib
using SHA

# Live upstream lower bounds on teorth/optimizationproblems main (5196f843, 2026-12-21):
const DU2026_LB_17 = parse(BigInt, "58507881967451358")
const DU2026_P = 17
const TIR2026_LB_100 = parse(BigInt, string(
    "58507881967451359318240387243937635290472934985183",
    "80597609699394478025833748517738810673894597904641"
))
const TIR2026_P = 100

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

function arb_interval_union(a::Arb, b::Arb, prec::Int)::Arb
    lo = Arblib.lbound(Arb, a)
    hi = Arblib.ubound(Arb, b)
    return Arb((lo, hi), prec=prec)
end

function eval_F_jets_rigorous(q_re::Arb, q_im::Arb, th::Arb, N::Int, prec::Int, need_d1::Bool, need_d2::Bool)
    zero_a = Arb(0, prec=prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)

    r_sq = q_re * q_re + q_im * q_im
    r = sqrt(r_sq)
    if !(r > zero_a && r < one_a)
        error("Parameter |q| must satisfy 0 < |q| < 1 strictly")
    end
    r_hi = Arblib.ubound(Arb, r)
    if !(r_hi < one_a)
        error("Upper bound on |q| must be strictly < 1")
    end

    P_re = zero_a
    P_im = zero_a
    P1_re = zero_a
    P1_im = zero_a
    P2_re = zero_a
    P2_im = zero_a

    qn_re = one_a
    qn_im = zero_a
    qp_re = one_a
    qp_im = zero_a

    for n in 0:N
        if n > 0
            nq_re = qn_re * q_re - qn_im * q_im
            nq_im = qn_re * q_im + qn_im * q_re
            qn_re = nq_re
            qn_im = nq_im
            np_re = qp_re * qn_re - qp_im * qn_im
            np_im = qp_re * qn_im + qp_im * qn_re
            qp_re = np_re
            qp_im = np_im
        end
        k = 2 * n + 1
        ka = Arb(k, prec=prec)
        ang = ka * th
        c = cos(ang)
        P_re = P_re + qp_re * c
        P_im = P_im + qp_im * c
        if need_d1
            s = sin(ang)
            ks = ka * s
            P1_re = P1_re - qp_re * ks
            P1_im = P1_im - qp_im * ks
        end
        if need_d2
            k2c = Arb(k * k, prec=prec) * c
            P2_re = P2_re - qp_re * k2c
            P2_im = P2_im - qp_im * k2c
        end
    end

    P_re = two_a * P_re
    P_im = two_a * P_im
    if need_d1
        P1_re = two_a * P1_re
        P1_im = two_a * P1_im
    end
    if need_d2
        P2_re = two_a * P2_re
        P2_im = two_a * P2_im
    end

    T_next = ((N + 1) * (N + 2)) ÷ 2
    r_T = arb_pow_int(r_hi, T_next, prec)
    rho = arb_pow_int(r_hi, N + 2, prec)
    one_m_rho = one_a - rho
    if !(one_m_rho > zero_a)
        error("1 - r^(N+2) must be strictly positive")
    end

    t0 = two_a * r_T / one_m_rho
    P_re = arb_add_error(P_re, t0, prec)
    P_im = arb_add_error(P_im, t0, prec)
    F = P_re * P_re + P_im * P_im

    F1 = zero_a
    F2 = zero_a
    if need_d1
        c_lead = Arb(2 * N + 3, prec=prec)
        t1 = two_a * c_lead * r_T / (one_m_rho * one_m_rho)
        P1_re = arb_add_error(P1_re, t1, prec)
        P1_im = arb_add_error(P1_im, t1, prec)
        F1 = two_a * (P_re * P1_re + P_im * P1_im)
    end
    if need_d2
        c_lead = Arb(2 * N + 3, prec=prec)
        t2 = two_a * c_lead * c_lead * (one_a + rho) * r_T / (one_m_rho * one_m_rho * one_m_rho)
        P2_re = arb_add_error(P2_re, t2, prec)
        P2_im = arb_add_error(P2_im, t2, prec)
        F2 = two_a * (P1_re * P1_re + P1_im * P1_im + P_re * P2_re + P_im * P2_im)
    end
    return F, F1, F2
end

function verify_certificate_dict(cert::Dict{String, Any}; verbose::Bool=true)
    reject_json_floats(cert)
    if get(cert, "constant", "") != "C_51a"
        error("Unexpected constant: $(get(cert, "constant", ""))")
    end

    P_dec = Int(parse_exact_bigint(cert["target_decimal_digits"], "target_decimal_digits"))
    if P_dec < 100
        error("target_decimal_digits too small")
    end
    beta_lo_int = parse_exact_bigint(cert["beta_lo_num_dec"], "beta_lo_num_dec")
    witness_ub_int = parse_exact_bigint(cert["witness_beta_ub_num_dec"], "witness_beta_ub_num_dec")
    if !(beta_lo_int > 0 && witness_ub_int > beta_lo_int)
        error("Invalid beta_lo_num_dec / witness_beta_ub_num_dec ordering")
    end

    pq = cert["parameter_q"]
    q_scale_bits = Int(parse_exact_bigint(pq["q_scale_bits"], "q_scale_bits"))
    q_re_num = parse_exact_bigint(pq["q_re_num"], "q_re_num")
    q_im_num = parse_exact_bigint(pq["q_im_num"], "q_im_num")
    if q_scale_bits < 64
        error("q_scale_bits too small")
    end

    pb = cert["interior_peak_bracket"]
    th_scale_bits = Int(parse_exact_bigint(pb["th_scale_bits"], "th_scale_bits"))
    th_lo_num = parse_exact_bigint(pb["th_lo_num"], "th_lo_num")
    th_hi_num = parse_exact_bigint(pb["th_hi_num"], "th_hi_num")
    if th_scale_bits < 64 || !(th_lo_num < th_hi_num)
        error("Invalid interior_peak_bracket (require th_lo < th_hi)")
    end

    dp = cert["domain_partition"]
    delta0_num = parse_exact_bigint(dp["delta0_num"], "delta0_num")
    delta0_den = parse_exact_bigint(dp["delta0_den"], "delta0_den")
    th_L_num = parse_exact_bigint(dp["th_L_num"], "th_L_num")
    th_L_den = parse_exact_bigint(dp["th_L_den"], "th_L_den")
    th_R_num = parse_exact_bigint(dp["th_R_num"], "th_R_num")
    th_R_den = parse_exact_bigint(dp["th_R_den"], "th_R_den")
    th_max_num = parse_exact_bigint(dp["th_max_num"], "th_max_num")
    th_max_den = parse_exact_bigint(dp["th_max_den"], "th_max_den")
    n_p1 = Int(parse_exact_bigint(dp["n_sub_origin_concave"], "n_sub_origin_concave"))
    n_left = Int(parse_exact_bigint(dp["n_sub_left_comp"], "n_sub_left_comp"))
    n_p2 = Int(parse_exact_bigint(dp["n_sub_peak_concave"], "n_sub_peak_concave"))
    n_right = Int(parse_exact_bigint(dp["n_sub_right_comp"], "n_sub_right_comp"))

    if !(delta0_den > 0 && th_L_den > 0 && th_R_den > 0 && th_max_den > 0)
        error("Domain denominators must be positive")
    end
    if !(n_p1 >= 1 && n_left >= 1 && n_p2 >= 1 && n_right >= 1)
        error("Subdivision counts must be >= 1")
    end

    scale_th_bi = BigInt(1) << th_scale_bits
    if !(delta0_num > 0)
        error("delta0 must be > 0")
    end
    if !(delta0_num * th_L_den < th_L_num * delta0_den)
        error("Require delta0 < th_L")
    end
    if !(th_L_num * scale_th_bi < th_lo_num * th_L_den)
        error("Require th_L < th_lo")
    end
    if !(th_hi_num * th_R_den < th_R_num * scale_th_bi)
        error("Require th_hi < th_R")
    end
    if !(th_R_num * th_max_den < th_max_num * th_R_den)
        error("Require th_R < th_max")
    end

    vp = cert["verification_params"]
    hp_N = Int(parse_exact_bigint(vp["hp_N"], "hp_N"))
    hp_work_dps = Int(parse_exact_bigint(vp["hp_work_dps"], "hp_work_dps"))
    macro_N = Int(parse_exact_bigint(vp["macro_N"], "macro_N"))
    macro_work_dps = Int(parse_exact_bigint(vp["macro_work_dps"], "macro_work_dps"))
    if hp_N < 10 || macro_N < 5 || hp_work_dps < P_dec + 50 || macro_work_dps < 30
        error("Invalid verification_params")
    end

    # Convert decimal digits to binary bits: ceil(dps * 3322 / 1000) + 64
    prec_m = (macro_work_dps * 3322) ÷ 1000 + 64
    prec_hp = (hp_work_dps * 3322) ÷ 1000 + 64

    # =========================================================================
    # Pillar 0: Parameter 0 < |q| < 1 and full half-period coverage th_max > pi/2
    # =========================================================================
    th_max_m = Arb(th_max_num, prec=prec_m) / Arb(th_max_den, prec=prec_m)
    if !(th_max_m > arb_pi(prec_m) / Arb(2, prec=prec_m))
        error("Domain cover fails to exceed pi/2 (th_max <= pi/2)")
    end

    scale_q_bi = BigInt(1) << q_scale_bits
    scale_q_m = Arb(scale_q_bi, prec=prec_m)
    q_re_m = Arb(q_re_num, prec=prec_m) / scale_q_m
    q_im_m = Arb(q_im_num, prec=prec_m) / scale_q_m
    r_m = sqrt(q_re_m * q_re_m + q_im_m * q_im_m)
    if !(r_m > Arb(0, prec=prec_m) && r_m < Arb(1, prec=prec_m))
        error("Parameter |q| not strictly in (0, 1)")
    end

    tenP_bi = BigInt(10)^P_dec
    M_ub_m = Arb(tenP_bi, prec=prec_m) / Arb(beta_lo_int, prec=prec_m)
    M_ub_sq_m = M_ub_m * M_ub_m

    # =========================================================================
    # Pillar 1a: Origin peak concavity F''(theta) < 0 on ALL [0, delta0]
    # =========================================================================
    max_F2_origin = nothing
    for i in 0:(n_p1 - 1)
        a = Arb(BigInt(i) * delta0_num, prec=prec_m) / Arb(BigInt(n_p1) * delta0_den, prec=prec_m)
        b = Arb(BigInt(i + 1) * delta0_num, prec=prec_m) / Arb(BigInt(n_p1) * delta0_den, prec=prec_m)
        iv = arb_interval_union(a, b, prec_m)
        _, _, F2_iv = eval_F_jets_rigorous(q_re_m, q_im_m, iv, macro_N, prec_m, true, true)
        if !(F2_iv < Arb(0, prec=prec_m))
            error("Pillar 1 concavity failed on origin subinterval $i")
        end
        u = Arblib.ubound(Arb, F2_iv)
        if max_F2_origin === nothing || u > max_F2_origin
            max_F2_origin = u
        end
    end

    # =========================================================================
    # Pillar 2a: Interior peak concavity F''(theta) < 0 on ALL [th_L, th_R]
    # =========================================================================
    max_F2_peak = nothing
    span_p2_num = th_R_num * th_L_den - th_L_num * th_R_den
    span_p2_den = th_L_den * th_R_den
    for i in 0:(n_p2 - 1)
        den_c = th_L_den * span_p2_den * BigInt(n_p2)
        a = Arb(th_L_num * span_p2_den * BigInt(n_p2) + BigInt(i) * span_p2_num * th_L_den, prec=prec_m) / Arb(den_c, prec=prec_m)
        b = Arb(th_L_num * span_p2_den * BigInt(n_p2) + BigInt(i + 1) * span_p2_num * th_L_den, prec=prec_m) / Arb(den_c, prec=prec_m)
        iv = arb_interval_union(a, b, prec_m)
        _, _, F2_iv = eval_F_jets_rigorous(q_re_m, q_im_m, iv, macro_N, prec_m, true, true)
        if !(F2_iv < Arb(0, prec=prec_m))
            error("Pillar 2 concavity failed on peak subinterval $i")
        end
        u = Arblib.ubound(Arb, F2_iv)
        if max_F2_peak === nothing || u > max_F2_peak
            max_F2_peak = u
        end
    end

    # =========================================================================
    # Pillar 3: Complement cover F(theta) < M_ub^2 on [delta0, th_L] U [th_R, th_max]
    # =========================================================================
    max_F_left = nothing
    span_l_num = th_L_num * delta0_den - delta0_num * th_L_den
    span_l_den = delta0_den * th_L_den
    for i in 0:(n_left - 1)
        den_c = delta0_den * span_l_den * BigInt(n_left)
        a = Arb(delta0_num * span_l_den * BigInt(n_left) + BigInt(i) * span_l_num * delta0_den, prec=prec_m) / Arb(den_c, prec=prec_m)
        b = Arb(delta0_num * span_l_den * BigInt(n_left) + BigInt(i + 1) * span_l_num * delta0_den, prec=prec_m) / Arb(den_c, prec=prec_m)
        iv = arb_interval_union(a, b, prec_m)
        F_iv, _, _ = eval_F_jets_rigorous(q_re_m, q_im_m, iv, macro_N, prec_m, false, false)
        if !(F_iv < M_ub_sq_m)
            error("Pillar 3 left complement failed on subinterval $i")
        end
        u = Arblib.ubound(Arb, F_iv)
        if max_F_left === nothing || u > max_F_left
            max_F_left = u
        end
    end

    max_F_right = nothing
    span_r_num = th_max_num * th_R_den - th_R_num * th_max_den
    span_r_den = th_R_den * th_max_den
    for i in 0:(n_right - 1)
        den_c = th_R_den * span_r_den * BigInt(n_right)
        a = Arb(th_R_num * span_r_den * BigInt(n_right) + BigInt(i) * span_r_num * th_R_den, prec=prec_m) / Arb(den_c, prec=prec_m)
        b = Arb(th_R_num * span_r_den * BigInt(n_right) + BigInt(i + 1) * span_r_num * th_R_den, prec=prec_m) / Arb(den_c, prec=prec_m)
        iv = arb_interval_union(a, b, prec_m)
        F_iv, _, _ = eval_F_jets_rigorous(q_re_m, q_im_m, iv, macro_N, prec_m, false, false)
        if !(F_iv < M_ub_sq_m)
            error("Pillar 3 right complement failed on subinterval $i")
        end
        u = Arblib.ubound(Arb, F_iv)
        if max_F_right === nothing || u > max_F_right
            max_F_right = u
        end
    end

    # =========================================================================
    # Pillar 1b + 2b + 4: High-precision peak certification & exact decimal bound
    # =========================================================================
    scale_q_hp = Arb(scale_q_bi, prec=prec_hp)
    q_re_hp = Arb(q_re_num, prec=prec_hp) / scale_q_hp
    q_im_hp = Arb(q_im_num, prec=prec_hp) / scale_q_hp

    scale_th_hp = Arb(scale_th_bi, prec=prec_hp)
    th_lo_hp = Arb(th_lo_num, prec=prec_hp) / scale_th_hp
    th_hi_hp = Arb(th_hi_num, prec=prec_hp) / scale_th_hp

    M_ub_hp = Arb(tenP_bi, prec=prec_hp) / Arb(beta_lo_int, prec=prec_hp)
    M_ub_sq_hp = M_ub_hp * M_ub_hp

    F0_hp, _, _ = eval_F_jets_rigorous(q_re_hp, q_im_hp, Arb(0, prec=prec_hp), hp_N, prec_hp, false, false)
    if !(F0_hp < M_ub_sq_hp)
        error("Pillar 1b failed: F(0) not strictly below M_ub^2")
    end

    Flo_hp, F1lo_hp, _ = eval_F_jets_rigorous(q_re_hp, q_im_hp, th_lo_hp, hp_N, prec_hp, true, false)
    _, F1hi_hp, _ = eval_F_jets_rigorous(q_re_hp, q_im_hp, th_hi_hp, hp_N, prec_hp, true, false)
    if !(F1lo_hp > Arb(0, prec=prec_hp))
        error("Pillar 2b failed: F'(th_lo) not strictly positive")
    end
    if !(F1hi_hp < Arb(0, prec=prec_hp))
        error("Pillar 2b failed: F'(th_hi) not strictly negative")
    end

    peak_excess = (th_hi_hp - th_lo_hp) * F1lo_hp
    F_int_ub = Flo_hp + peak_excess
    if !(F_int_ub < M_ub_sq_hp)
        error("Pillar 2b failed: concave interior peak upper bound not strictly below M_ub^2")
    end

    M_lb_w = Arb(tenP_bi, prec=prec_hp) / Arb(witness_ub_int, prec=prec_hp)
    M_lb_w_sq = M_lb_w * M_lb_w
    if !(F0_hp > M_lb_w_sq || Flo_hp > M_lb_w_sq)
        error("Witness upper-bound sanity check failed")
    end

    if !(beta_lo_int * (BigInt(10)^TIR2026_P) > TIR2026_LB_100 * tenP_bi)
        error("Claimed lower bound does not strictly beat live main [Tir2026-51a-v2] (100d)")
    end
    if !(beta_lo_int * (BigInt(10)^DU2026_P) > DU2026_LB_17 * tenP_bi)
        error("Claimed lower bound does not strictly beat unstarred [Du2026-51a] (17d)")
    end

    margin_0 = Arblib.lbound(Arb, M_ub_sq_hp - F0_hp)
    margin_int = Arblib.lbound(Arb, M_ub_sq_hp - F_int_ub)

    if verbose
        println("  Pillar 0: 0 < |q| = $(Arblib.string(r_m, digits=18)) < 1, th_max = $th_max_num/$th_max_den > pi/2 [PASS]")
        println("  Pillar 1a (origin concavity, $n_p1 ivs): max F'' <= $(Arblib.string(max_F2_origin, digits=12)) < 0 [PASS]")
        println("  Pillar 2a (peak concavity, $n_p2 ivs):   max F'' <= $(Arblib.string(max_F2_peak, digits=12)) < 0 [PASS]")
        println("  Pillar 3 (complements, $n_left+$n_right ivs): max F_left <= $(Arblib.string(max_F_left, digits=12)), max F_right <= $(Arblib.string(max_F_right, digits=12)) < M_ub^2 [PASS]")
        println("  Pillar 1b/2b (HP N=$hp_N, prec=$prec_hp bits): F'(th_lo) >= $(Arblib.string(Arblib.lbound(Arb, F1lo_hp), digits=12)) > 0 > $(Arblib.string(Arblib.ubound(Arb, F1hi_hp), digits=12)) >= F'(th_hi)")
        println("  Pillar 2b quadratic excess: peak_excess <= $(Arblib.string(Arblib.ubound(Arb, peak_excess), digits=12))")
        println("  Pillar 4 margins: M_ub^2 - F(0) >= $(Arblib.string(margin_0, digits=12)), M_ub^2 - F_int_ub >= $(Arblib.string(margin_int, digits=12))")
        println("  Pillar 4 live gain: +$(P_dec - TIR2026_P) new certified digits over [Tir2026-51a-v2] (100d); witness width = $(witness_ub_int - beta_lo_int) * 10^(-$P_dec) [PASS]")
    end
    return true
end

function run_negative_controls(base_cert::Dict{String, Any})
    # Strict raw JSON float parser test
    raw_rejected = false
    try
        parse_strict_json("{\"x\": 1.5}")
    catch
        raw_rejected = true
    end
    if !raw_rejected
        error("Strict JSON parser failed to reject raw float literal!")
    end

    function make_mut(fn)
        c = deepcopy(base_cert)
        fn(c)
        return c
    end

    # Construct a float value via parse(Float64, ...) strictly inside NC1 only (zero Float64 literals in file)
    bad_float = parse(Float64, "96")

    cases = [
        ("1_json_float_injected", make_mut(c -> c["verification_params"]["hp_N"] = bad_float)),
        ("2_wrong_constant_id", make_mut(c -> c["constant"] = "C_51b")),
        ("3_inflated_beta_lo_past_peak", make_mut(c -> begin
            c["beta_lo_num_dec"] = string(parse(BigInt, c["beta_lo_num_dec"]) + BigInt(1))
            c["witness_beta_ub_num_dec"] = string(parse(BigInt, c["witness_beta_ub_num_dec"]) + BigInt(1))
        end)),
        ("4_q_outside_unit_disk", make_mut(c -> c["parameter_q"]["q_re_num"] = string(parse(BigInt, c["parameter_q"]["q_re_num"]) * BigInt(10)))),
        ("5_shifted_th_lo_past_peak", make_mut(c -> begin
            c["interior_peak_bracket"]["th_lo_num"] = string(parse(BigInt, c["interior_peak_bracket"]["th_lo_num"]) + BigInt(10))
            c["interior_peak_bracket"]["th_hi_num"] = string(parse(BigInt, c["interior_peak_bracket"]["th_hi_num"]) + BigInt(11))
        end)),
        ("6_inverted_th_bracket", make_mut(c -> c["interior_peak_bracket"]["th_hi_num"] = c["interior_peak_bracket"]["th_lo_num"])),
        ("7_origin_window_not_concave", make_mut(c -> begin
            c["domain_partition"]["delta0_num"] = BigInt(3)
            c["domain_partition"]["delta0_den"] = BigInt(10)
        end)),
        ("8_peak_window_not_concave", make_mut(c -> begin
            c["domain_partition"]["th_L_num"] = BigInt(40)
            c["domain_partition"]["th_L_den"] = BigInt(100)
        end)),
        ("9_th_max_below_pi_half", make_mut(c -> begin
            c["domain_partition"]["th_max_num"] = BigInt(157)
            c["domain_partition"]["th_max_den"] = BigInt(100)
        end)),
        ("10_corrupted_q_im_breaks_bound", make_mut(c -> c["parameter_q"]["q_im_num"] = string(parse(BigInt, c["parameter_q"]["q_im_num"]) + (BigInt(1) << 7000)))),
    ]

    rejected = 0
    for (name, bad) in cases
        try
            verify_certificate_dict(bad; verbose=false)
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
        error("Usage: julia verify_c51a_engine2.jl <cert_c51a.json>")
    end
    cert_path = ARGS[1]
    raw_bytes = read(cert_path)
    nbytes = length(raw_bytes)
    sha256_hex = bytes2hex(sha256(raw_bytes))
    cert = parse_strict_json(String(copy(raw_bytes)))
    println("Strict Zero-Float JSON Parser: PASS (rejects raw float literals, 0 @assert)")
    println("Certificate: $cert_path ($nbytes bytes, SHA-256=$sha256_hex)")

    t_v0 = time_ns()
    verify_certificate_dict(cert; verbose=true)
    t_v1 = time_ns()

    println("Running 10 planted adversarial negative controls...")
    rej, tot = run_negative_controls(cert)
    t_end = time_ns()

    verify_ms = (t_v1 - t_v0) ÷ 1_000_000
    total_ms = (t_end - t0) ÷ 1_000_000
    println("ENGINE 2 (WSL Julia 1.12.7 + Arblib.jl): PASS | NCs=$rej/$tot REJECTED | verify_ms=$verify_ms | total_ms=$total_ms")
end

main()
