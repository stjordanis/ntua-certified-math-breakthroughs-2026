#!/usr/bin/env julia
#=
Disjoint Independent Zero-Float Verifier (Engine 2 — Julia 1.12 / MPFR Directed Rounding)
for C_97a Upper Bound (Reciprocal Fourier Extremal Constant at A = 4).

Uses ONLY exact BigInt / Rational{BigInt} algebra + MPFR hardware directed rounding
(setrounding(BigFloat, RoundDown) and RoundUp at 3600 bits) with ZERO Float64 in any proof step.
=#
using JSON3

const BF_PREC = 3600
setprecision(BigFloat, BF_PREC)

struct BFInterval
    lo::BigFloat
    hi::BigFloat
    function BFInterval(a::BigFloat, b::BigFloat)
        a <= b || error("Invalid BFInterval: lo > hi")
        new(a, b)
    end
end

iv_from_int(n::Integer) = BFInterval(BigFloat(n), BigFloat(n))

function iv_from_rat(r::Rational{BigInt})
    lo = setrounding(BigFloat, RoundDown) do
        BigFloat(numerator(r)) / BigFloat(denominator(r))
    end
    hi = setrounding(BigFloat, RoundUp) do
        BigFloat(numerator(r)) / BigFloat(denominator(r))
    end
    return BFInterval(lo, hi)
end

function iv_from_rat_pair(rlo::Rational{BigInt}, rhi::Rational{BigInt})
    rlo <= rhi || error("iv_from_rat_pair: rlo > rhi")
    lo = setrounding(BigFloat, RoundDown) do
        BigFloat(numerator(rlo)) / BigFloat(denominator(rlo))
    end
    hi = setrounding(BigFloat, RoundUp) do
        BigFloat(numerator(rhi)) / BigFloat(denominator(rhi))
    end
    return BFInterval(lo, hi)
end

Base.:-(x::BFInterval) = BFInterval(-x.hi, -x.lo)

function Base.:+(x::BFInterval, y::BFInterval)
    lo = setrounding(BigFloat, RoundDown) do; x.lo + y.lo; end
    hi = setrounding(BigFloat, RoundUp) do; x.hi + y.hi; end
    return BFInterval(lo, hi)
end

function Base.:-(x::BFInterval, y::BFInterval)
    lo = setrounding(BigFloat, RoundDown) do; x.lo - y.hi; end
    hi = setrounding(BigFloat, RoundUp) do; x.hi - y.lo; end
    return BFInterval(lo, hi)
end

function Base.:*(x::BFInterval, y::BFInterval)
    lo = setrounding(BigFloat, RoundDown) do
        min(x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi)
    end
    hi = setrounding(BigFloat, RoundUp) do
        max(x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi)
    end
    return BFInterval(lo, hi)
end

function Base.:/(x::BFInterval, y::BFInterval)
    y.lo > 0 || error("BFInterval division requires strictly positive divisor")
    lo = setrounding(BigFloat, RoundDown) do
        min(x.lo / y.lo, x.lo / y.hi, x.hi / y.lo, x.hi / y.hi)
    end
    hi = setrounding(BigFloat, RoundUp) do
        max(x.lo / y.lo, x.lo / y.hi, x.hi / y.lo, x.hi / y.hi)
    end
    return BFInterval(lo, hi)
end

function iv_sqrt(x::BFInterval)
    x.lo >= 0 || error("iv_sqrt of negative interval")
    lo = setrounding(BigFloat, RoundDown) do; sqrt(x.lo); end
    hi = setrounding(BigFloat, RoundUp) do; sqrt(x.hi); end
    return BFInterval(lo, hi)
end

function iv_exp_neg(x::BFInterval)
    x.lo >= 0 || error("iv_exp_neg requires x >= 0")
    lo = setrounding(BigFloat, RoundDown) do; exp(-x.hi); end
    hi = setrounding(BigFloat, RoundUp) do; exp(-x.lo); end
    return BFInterval(lo, hi)
end

function iv_pi()
    lo = setrounding(BigFloat, RoundDown) do; BigFloat(pi); end
    hi = setrounding(BigFloat, RoundUp) do; BigFloat(pi); end
    return BFInterval(lo, hi)
end

function iv_erfc_scalar(x::BigFloat, sqrt_pi::BFInterval)
    x >= 0 || error("iv_erfc_scalar requires x >= 0")
    if x == 0
        return iv_from_int(1)
    end
    x_iv = BFInterval(x, x)
    x2_iv = x_iv * x_iv
    ex2 = iv_exp_neg(x2_iv)
    if x <= BigFloat(10)
        # Positive-term Kummer series with exact geometric tail bound
        two_x2 = iv_from_int(2) * x2_iv
        term = x_iv
        s = x_iv
        n = 1
        while true
            term = (term * two_x2) / iv_from_int(2 * n + 1)
            s = s + term
            q_hi = setrounding(BigFloat, RoundUp) do
                two_x2.hi / BigFloat(2 * n + 3)
            end
            if q_hi < BigFloat(1) / BigFloat(2) && term.hi < BigFloat(2)^(-(BF_PREC - 80))
                tail_hi = setrounding(BigFloat, RoundUp) do
                    term.hi * q_hi / (BigFloat(1) - q_hi)
                end
                s = BFInterval(s.lo, setrounding(BigFloat, RoundUp) do; s.hi + tail_hi; end)
                break
            end
            n += 1
        end
        erf_iv = (iv_from_int(2) * ex2 * s) / sqrt_pi
        res = iv_from_int(1) - erf_iv
        return BFInterval(max(BigFloat(0), res.lo), res.hi)
    else
        # Exact Stieltjes/Laplace continued fraction with alternating convergents C_{2k} < F(x) < C_{2k+1}
        M = 180
        while true
            function eval_cf(depth::Int)
                d = x_iv
                for j in (depth - 1):-1:1
                    d = x_iv + (iv_from_rat(Rational{BigInt}(j, 2)) / d)
                end
                return iv_from_int(1) / d
            end
            c_even = eval_cf(M)
            c_odd = eval_cf(M + 1)
            c_even.lo <= c_odd.hi || error("Stieltjes CF ordering failure")
            f_iv = BFInterval(c_even.lo, c_odd.hi)
            res = (ex2 * f_iv) / sqrt_pi
            if (res.hi - res.lo) < BigFloat(2)^(-450) || M >= 640
                return res
            end
            M *= 2
        end
    end
end

function iv_erfc(x::BFInterval, sqrt_pi::BFInterval)
    x.lo >= 0 || error("iv_erfc requires x >= 0")
    lo_iv = iv_erfc_scalar(x.hi, sqrt_pi)
    hi_iv = iv_erfc_scalar(x.lo, sqrt_pi)
    return BFInterval(lo_iv.lo, hi_iv.hi)
end

function horner_iv(coeffs::Vector{BFInterval}, z::BFInterval)
    acc = coeffs[end]
    for i in (length(coeffs) - 1):-1:1
        acc = acc * z + coeffs[i]
    end
    return acc
end

function refine_certified_subbracket(poly_iv::Vector{BFInterval}, poly_bf::Vector{BigFloat},
                                     blo::Rational{BigInt}, bhi::Rational{BigInt}, label::String, idx::Int)
    lo_iv = iv_from_rat(blo)
    hi_iv = iv_from_rat(bhi)
    z = (lo_iv.hi + hi_iv.lo) / BigFloat(2)
    d = length(poly_bf) - 1
    for _ in 1:12
        v = poly_bf[end]
        dv = BigFloat(0)
        for k in d:-1:1
            dv = dv * z + v
            v = v * z + poly_bf[k]
        end
        dv == 0 && break
        step = v / dv
        zn = z - step
        if lo_iv.hi < zn < hi_iv.lo
            z = zn
        end
        abs(step) < BigFloat(2)^(-2000) && break
    end
    for sh in (1800, 1700, 1600, 1500)
        rad = BigFloat(2)^(-sh)
        rlo = setrounding(BigFloat, RoundDown) do; z - rad; end
        rhi = setrounding(BigFloat, RoundUp) do; z + rad; end
        if !(lo_iv.hi <= rlo && rhi <= hi_iv.lo)
            continue
        end
        vlo = horner_iv(poly_iv, BFInterval(rlo, rlo))
        vhi = horner_iv(poly_iv, BFInterval(rhi, rhi))
        if (vlo.hi < 0 && vhi.lo > 0) || (vlo.lo > 0 && vhi.hi < 0)
            return BFInterval(rlo, rhi)
        end
    end
    error("[$label] Failed to certify ultra-tight opposite-sign sub-bracket at root $idx")
end

function parse_rat(s::AbstractString)::Rational{BigInt}
    parts = split(s, "/")
    if length(parts) == 1
        return Rational{BigInt}(parse(BigInt, parts[1]), big(1))
    elseif length(parts) == 2
        den = parse(BigInt, parts[2])
        den > 0 || error("Non-positive denominator in $s")
        return Rational{BigInt}(parse(BigInt, parts[1]), den)
    else
        error("Malformed rational: $s")
    end
end

function clear_denoms_prim(poly::Vector{Rational{BigInt}})::Vector{BigInt}
    L = big(1)
    for r in poly; L = lcm(L, denominator(r)); end
    ints = [numerator(r) * (L ÷ denominator(r)) for r in poly]
    g = big(0)
    for v in ints; g = gcd(g, abs(v)); end
    return g > 1 ? [v ÷ g for v in ints] : ints
end

function poly_sign_at_rat(P::Vector{BigInt}, r::Rational{BigInt})::Int
    num = numerator(r); den = denominator(r)
    d = length(P) - 1
    val = P[d + 1]
    dp = big(1)
    for k in d:-1:1
        dp *= den
        val = val * num + P[k] * dp
    end
    return val > 0 ? 1 : (val < 0 ? -1 : 0)
end

function taylor_shift_z(P::Vector{BigInt}, shift::BigInt)::Vector{BigInt}
    d = length(P) - 1
    Q = copy(P)
    for k in 0:(d - 1)
        for j in (d - 1):-1:k
            Q[j + 1] += shift * Q[j + 2]
        end
    end
    return Q
end

function sign_vars(C::Vector{BigInt})::Int
    v = 0; last = 0
    for c in C
        c == 0 && continue
        s = c > 0 ? 1 : -1
        if last != 0 && s != last; v += 1; end
        last = s
    end
    return v
end

function mobius_vars_dyadic(P::Vector{BigInt}, a_num::BigInt, b_num::BigInt, k_shift::Int)::Int
    d = length(P) - 1
    w_int = b_num - a_num
    w_int > 0 || error("mobius_vars_dyadic requires a < b")
    H = k_shift == 0 ? copy(P) : [P[j + 1] << (k_shift * (d - j)) for j in 0:d]
    if a_num != 0; H = taylor_shift_z(H, a_num); end
    if w_int != 1
        wp = big(1)
        for j in 0:d
            H[j + 1] *= wp
            wp *= w_int
        end
    end
    reverse!(H)
    return sign_vars(taylor_shift_z(H, big(1)))
end

function pick_dyadic_between(lo::Rational{BigInt}, hi::Rational{BigInt})
    lo < hi || error("pick_dyadic_between requires lo < hi")
    k = 0
    while true
        scale = big(1) << k
        m = fld(numerator(lo) * scale, denominator(lo)) + 1
        if m * denominator(hi) < numerator(hi) * scale
            return m, k
        end
        k += 1
    end
end

function certify_vca(P_int::Vector{BigInt}, left_b::Rational{BigInt}, Y_tail::Int,
                     tight_brs::Vector{Tuple{Rational{BigInt}, Rational{BigInt}}}, label::String)
    shifted = taylor_shift_z(P_int, big(Y_tail))
    all(!=(0), shifted) || error("[$label] Zero coefficient in shifted-Taylor tail")
    sign_vars(shifted) == 0 || error("[$label] Non-zero sign variations in shifted-Taylor tail at Y=$Y_tail")
    poly_sign_at_rat(P_int, left_b) != 0 || error("[$label] Vanishes at left_b")
    poly_sign_at_rat(P_int, Rational{BigInt}(Y_tail, 1)) != 0 || error("[$label] Vanishes at Y_tail")

    L0_k = left_b == 0 ? 0 : 8
    L0_num = left_b == 0 ? big(0) : fld(numerator(left_b) << L0_k, denominator(left_b))

    n_roots = length(tight_brs)
    prev_hi = left_b
    for (j, (blo, bhi)) in enumerate(tight_brs)
        blo < bhi || error("[$label] Bad bracket $j")
        blo > prev_hi || error("[$label] Overlapping bracket $j")
        prev_hi = bhi
    end
    prev_hi < Rational{BigInt}(Y_tail, 1) || error("[$label] Last bracket >= Y_tail")

    pts = Tuple{BigInt, Int}[(L0_num, L0_k)]
    for j in 2:n_roots
        push!(pts, pick_dyadic_between(tight_brs[j - 1][2], tight_brs[j][1]))
    end
    push!(pts, (big(Y_tail), 0))

    v1_leaves = Tuple{Rational{BigInt}, Rational{BigInt}}[]
    calls = Ref(0)

    function proc(an::BigInt, ak::Int, bn::BigInt, bk::Int, depth::Int)
        depth <= 40 || error("[$label] VCA depth exceeded")
        k = max(ak, bk)
        A = an << (k - ak)
        B = bn << (k - bk)
        calls[] += 1
        v = mobius_vars_dyadic(P_int, A, B, k)
        if v == 0
            return
        elseif v == 1
            push!(v1_leaves, (Rational{BigInt}(A, big(1) << k), Rational{BigInt}(B, big(1) << k)))
            return
        else
            mid_n = A + B
            mid_k = k + 1
            poly_sign_at_rat(P_int, Rational{BigInt}(mid_n, big(1) << mid_k)) != 0 || error("[$label] Root at midpoint")
            proc(A, k, mid_n, mid_k, depth + 1)
            proc(mid_n, mid_k, B, k, depth + 1)
        end
    end

    for i in 1:(length(pts) - 1)
        poly_sign_at_rat(P_int, Rational{BigInt}(pts[i][1], big(1) << pts[i][2])) != 0 || error("[$label] Root at partition pt")
        proc(pts[i][1], pts[i][2], pts[i + 1][1], pts[i + 1][2], 0)
    end

    length(v1_leaves) == n_roots || error("[$label] VCA certified $(length(v1_leaves)) roots != $n_roots")
    for j in 1:n_roots
        llo, lhi = v1_leaves[j]
        blo, bhi = tight_brs[j]
        (llo < blo && bhi < lhi) || error("[$label] Tight bracket $j outside VCA leaf")
        slo = poly_sign_at_rat(P_int, blo)
        shi = poly_sign_at_rat(P_int, bhi)
        (slo != 0 && shi != 0 && slo * shi < 0) || error("[$label] Opposite-sign check failed at $j")
    end
    return calls[], length(v1_leaves)
end

function verify_cert(cert::Dict, pi_iv::BFInterval, sqrt_pi::BFInterval; verbose::Bool=true)
    t0 = time()
    D = Int(cert["degree_D"])
    Mx = Int(cert["Mx"])
    Mt = Int(cert["Mt"])
    c_rat = Rational{BigInt}(parse(BigInt, string(cert["c_num"])), parse(BigInt, string(cert["c_den"])))
    c_rat > 0 || error("c must be positive")
    S0_rat = Rational{BigInt}(parse(BigInt, string(cert["S0_sigma_lower_num"])), parse(BigInt, string(cert["S0_sigma_lower_den"])))
    Yp = Int(cert["Y_tail_p"])
    Yq = Int(cert["Y_tail_q"])
    target_C = parse_rat(string(cert["claimed_upper_bound_rational"]))
    target_J = parse_rat(string(cert["claimed_J_lower_bound_rational"]))

    p_strs = cert["p_coeffs_rational"]
    length(p_strs) == D + 1 || error("Wrong number of p coeffs")
    a_rat = [parse_rat(string(s)) for s in p_strs]
    a_rat[1] == 1 || error("p(0) != 1")
    a_rat[end] != 0 || error("Leading coeff is 0")

    u_brs = [(parse_rat(string(b[1])), parse_rat(string(b[2]))) for b in cert["u_root_brackets"]]
    s_brs = [(parse_rat(string(b[1])), parse_rat(string(b[2]))) for b in cert["sigma_root_brackets"]]
    length(u_brs) == Mx || error("u_root_brackets length mismatch")
    length(s_brs) == Mt || error("sigma_root_brackets length mismatch")

    # Exact Fourier transform Q(sigma)
    facts = [factorial(big(n)) for n in 0:(2 * D)]
    q_rat = zeros(Rational{BigInt}, D + 1)
    for j in 0:D
        s = Rational{BigInt}(0, 1)
        for k in j:D
            coeff = Rational{BigInt}(facts[2 * k + 1], facts[k - j + 1] * facts[2 * j + 1] * (big(4)^(k - j))) / (c_rat^k)
            s += a_rat[k + 1] * coeff
        end
        q_rat[j + 1] = iseven(j) ? s : -s
    end

    # Exact antiderivative ODEs
    function solve_ode(poly::Vector{Rational{BigInt}}, cv::Rational{BigInt})
        d = length(poly) - 1
        d == 0 && return Rational{BigInt}[], poly[1]
        A = zeros(Rational{BigInt}, d)
        two_c = 2 * cv
        A[d] = -poly[d + 1] / two_c
        for k in (d - 1):-1:1
            A[k] = ((2 * k + 1) * A[k + 1] - poly[k + 1]) / two_c
        end
        alpha = poly[1] - A[1]
        (A[1] + alpha == poly[1]) || error("ODE failed deg 0")
        for k in 1:(d - 1)
            ((2 * k + 1) * A[k + 1] - two_c * A[k] == poly[k + 1]) || error("ODE failed deg $k")
        end
        (-two_c * A[d] == poly[d + 1]) || error("ODE failed deg $d")
        return A, alpha
    end

    A_rat, alpha_G = solve_ode(a_rat, c_rat)
    B_rat, beta_Q = solve_ode(q_rat, Rational{BigInt}(1, 1))
    beta_Q == a_rat[1] || error("beta_Q != p(0)")

    # S0 < pi^2 / c < s_1
    c_iv = iv_from_rat(c_rat)
    sigma1_iv = (pi_iv * pi_iv) / c_iv
    S0_iv = iv_from_rat(S0_rat)
    S0_iv.hi < sigma1_iv.lo || error("Failed S0 < sigma_1")
    if Mt > 0
        sigma1_iv.hi < iv_from_rat(s_brs[1][1]).lo || error("s_1 not > sigma_1")
    end

    # Exact integer VCA + shifted-Taylor
    P_int = clear_denoms_prim(a_rat)
    Q_int = clear_denoms_prim(q_rat)
    cp, np = certify_vca(P_int, Rational{BigInt}(0, 1), Yp, u_brs, "p(u)")
    cq, nq = certify_vca(Q_int, S0_rat, Yq, s_brs, "Q(sigma)")
    poly_sign_at_rat(Q_int, S0_rat) > 0 || error("Q(sigma_1) <= 0")
    if verbose
        println("  [1/3] Exact Q(sigma), ODEs (beta_Q=$beta_Q), and integer VCA certified: p=$np ($cp calls), Q=$nq ($cq calls) [dt=$(round(time()-t0, digits=2))s]")
    end

    # 3600-bit MPFR directed-rounding antiderivatives
    a_iv = [iv_from_rat(r) for r in a_rat]
    q_iv = [iv_from_rat(r) for r in q_rat]
    a_bf = [BigFloat(numerator(r)) / BigFloat(denominator(r)) for r in a_rat]
    q_bf = [BigFloat(numerator(r)) / BigFloat(denominator(r)) for r in q_rat]
    A_iv = [iv_from_rat(r) for r in A_rat]
    B_iv = [iv_from_rat(r) for r in B_rat]
    alpha_iv = iv_from_rat(alpha_G)
    half_beta = iv_from_rat(beta_Q // 2)
    sqrt_c = iv_sqrt(c_iv)
    const_G = (alpha_iv * sqrt_pi) / (iv_from_int(2) * sqrt_c)

    function eval_FG(u_iv::BFInterval)
        x_iv = iv_sqrt(u_iv)
        er = iv_erfc(sqrt_c * x_iv, sqrt_pi)
        isempty(A_iv) && return -(const_G * er)
        return x_iv * horner_iv(A_iv, u_iv) * iv_exp_neg(c_iv * u_iv) - const_G * er
    end

    function eval_FH(sig_iv::BFInterval)
        s_iv = iv_sqrt(sig_iv)
        er = iv_erfc(s_iv, sqrt_pi)
        isempty(B_iv) && return -(half_beta * er)
        return (s_iv * horner_iv(B_iv, sig_iv) * iv_exp_neg(sig_iv)) / sqrt_pi - half_beta * er
    end

    L1_half = const_G
    for (j, (blo, bhi)) in enumerate(u_brs)
        u_iv = refine_certified_subbracket(a_iv, a_bf, blo, bhi, "p(u)", j)
        fg = iv_from_int(2) * eval_FG(u_iv)
        L1_half = isodd(j) ? (L1_half + fg) : (L1_half - fg)
    end
    L1_iv = iv_from_int(2) * L1_half
    L1_iv.lo > 0 || error("||G||_1 <= 0")

    pos_half = -eval_FH(sigma1_iv)
    for (j, (blo, bhi)) in enumerate(s_brs)
        s_iv = refine_certified_subbracket(q_iv, q_bf, blo, bhi, "Q(sigma)", j)
        fh = eval_FH(s_iv)
        pos_half = isodd(j) ? (pos_half + fh) : (pos_half - fh)
    end
    pos_iv = iv_from_int(2) * pos_half
    pos_iv.lo >= 0 || error("pos_iv < 0")

    J_iv = (iv_from_int(1) - iv_from_int(4) * pos_iv) / L1_iv
    J_iv.lo > 0 || error("J <= 0")
    C97_iv = iv_from_int(1) / J_iv

    target_J_iv = iv_from_rat(target_J)
    target_C_iv = iv_from_rat(target_C)
    J_iv.lo > target_J_iv.hi || error("J lower bound failed target")
    C97_iv.hi < target_C_iv.lo || error("C_97a upper bound failed target")

    if verbose
        println("  [2/3] $(BF_PREC)-bit MPFR outward intervals:")
        println("        ||G||_1      in [$(string(L1_iv.lo)[1:36]), $(string(L1_iv.hi)[1:36])]")
        println("        int (Ghat)_+ in [$(string(pos_iv.lo)[1:36]), $(string(pos_iv.hi)[1:36])]")
        println("        J = C^+(4)   in [$(string(J_iv.lo)[1:46]), $(string(J_iv.hi)[1:46])]")
        println("        C_97a = 1/J  in [$(string(C97_iv.lo)[1:46]), $(string(C97_iv.hi)[1:46])]")
        println("  [3/3] CERTIFIED: C^+(4) > $(cert["claimed_J_lower_bound_decimal"]) AND C_97a < $(cert["claimed_upper_bound_decimal"]) < $(cert["prior_live_record"])!")
    end
    return (L1=L1_iv, pos=pos_iv, J=J_iv, C97=C97_iv)
end

function main()
    t_all = time()
    cert_path = joinpath(@__DIR__, "c97a_ub_D294_cert.json")
    println("=== C_97a UB INDEPENDENT ZERO-FLOAT VERIFIER (ENGINE 2, JULIA 1.12 / MPFR $(BF_PREC)-bit) ===")
    println("Certificate: $cert_path")
    cert = JSON3.read(read(cert_path, String), Dict{String, Any})

    pi_iv = iv_pi()
    sqrt_pi = iv_sqrt(pi_iv)

    # Positive calibration: Gaussian p(u) = 1, c = 1
    cal1 = Dict{String, Any}(
        "degree_D" => 0, "Mx" => 0, "Mt" => 0, "c_num" => "1", "c_den" => "1",
        "S0_sigma_lower_num" => "9", "S0_sigma_lower_den" => "1",
        "Y_tail_p" => 1, "Y_tail_q" => 10,
        "claimed_upper_bound_rational" => "2/1", "claimed_upper_bound_decimal" => "2.0",
        "claimed_J_lower_bound_rational" => "1/2", "claimed_J_lower_bound_decimal" => "0.5",
        "prior_live_record" => "99", "p_coeffs_rational" => ["1/1"],
        "u_root_brackets" => Any[], "sigma_root_brackets" => Any[],
    )
    r1 = verify_cert(cal1, pi_iv, sqrt_pi; verbose=false)
    (r1.L1.lo <= sqrt_pi.hi && r1.L1.hi >= sqrt_pi.lo) || error("Calibration 1 failed")
    println("  [PASS] Calibration 1 (Gaussian p=1, c=1): ||G||_1 == sqrt(pi)")

    println("\n--- MAIN WORLD-RECORD CERTIFICATE ---")
    verify_cert(cert, pi_iv, sqrt_pi; verbose=true)

    println("\n--- HOSTILE NEGATIVE CONTROLS (4/4 MUST REJECT) ---")
    function expect_fail(name::String, mut::Dict{String, Any})
        ok_failed = false
        try
            verify_cert(mut, pi_iv, sqrt_pi; verbose=false)
        catch e
            println("  [PASS-REJECTED] $name: $(first(string(e), 90))")
            ok_failed = true
        end
        ok_failed || error("NEGATIVE CONTROL NOT REJECTED: $name")
    end

    c1 = deepcopy(cert); c1["claimed_upper_bound_rational"] = "851051119654438985519320/1000000000000000000000000"
    expect_fail("NC1_impossible_target", c1)

    c2 = deepcopy(cert); pop!(c2["u_root_brackets"]); c2["Mx"] = Int(c2["Mx"]) - 1
    expect_fail("NC2_dropped_root_VCA", c2)

    c3 = deepcopy(cert); c3["Y_tail_p"] = 300
    expect_fail("NC3_bad_Y_tail_p", c3)

    c4 = deepcopy(cert); c4["p_coeffs_rational"][1] = "1000001/1000000"
    expect_fail("NC4_bad_p0", c4)

    println("\nENGINE 2 ALL CHECKS PASSED (1/1 calibration, main WR certified, 4/4 negative controls rejected, total dt=$(round(time()-t_all, digits=2))s)!")
end

main()
