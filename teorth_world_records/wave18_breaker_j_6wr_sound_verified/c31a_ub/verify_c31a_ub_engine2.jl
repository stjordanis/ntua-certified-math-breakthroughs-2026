#!/usr/bin/env julia
#=
Disjoint Engine 2 independent verifier for C_31a UB (J=10 run-shortening redistribution
on Tomar [Tom2026] h=13 Lueker automaton certificate).

Orthogonality vs Engine 1 (Python pure Fraction + power-series Delta):
  - Written in Julia 1.12 using exact Rational{BigInt} for all algebraic/poset checks
    and 512-bit MPFR BigFloat with hardware RoundDown / RoundUp directed rounding.
  - Computes Delta via the DIRECT KL-divergence sum sum_{t=0}^{T-1} P_t log(P_t/Q_t)
    plus exact closed-form geometric tail (independent of the theta^d power series!).
  - Zero @assert macros (throws ErrorException / ArgumentError on any violation).
  - Portable paths via @__DIR__.
=#

using SHA

const MPFR_PREC = 512
setprecision(BigFloat, MPFR_PREC)

function parse_json_str_field(txt::String, key::String)::String
    m = match(Regex("\"" * key * "\"\\s*:\\s*\"([^\"]+)\""), txt)
    m === nothing && error("Missing string field: $key")
    return String(m.captures[1])
end

function parse_json_int_field(txt::String, key::String)::Int
    m = match(Regex("\"" * key * "\"\\s*:\\s*(-?[0-9]+)(?![.0-9eE])"), txt)
    m === nothing && error("Missing integer field: $key")
    return parse(Int, m.captures[1])
end

function reject_json_floats(txt::String)
    # Strip quoted strings first so text descriptions containing decimals are ignored
    stripped = replace(txt, r"\"(?:\\.|[^\"\\])*\"" => "\"\"")
    m = match(r"(?<![A-Za-z0-9_])-?[0-9]+\.[0-9]+", stripped)
    m !== nothing && error("JSON float literal rejected: $(m.match)")
    m2 = match(r"(?<![A-Za-z0-9_])-?[0-9]+(?:\.[0-9]+)?[eE][+-]?[0-9]+", stripped)
    m2 !== nothing && error("JSON scientific float literal rejected: $(m2.match)")
end

struct IV
    lo::BigFloat
    hi::BigFloat
end

function iv_from_rat(q::Rational{BigInt})::IV
    n = numerator(q)
    d = denominator(q)
    lo = setprecision(BigFloat, MPFR_PREC) do
        setrounding(BigFloat, RoundDown) do
            BigFloat(n) / BigFloat(d)
        end
    end
    hi = setprecision(BigFloat, MPFR_PREC) do
        setrounding(BigFloat, RoundUp) do
            BigFloat(n) / BigFloat(d)
        end
    end
    lo <= hi || error("Interval inversion in iv_from_rat")
    return IV(lo, hi)
end

function iv_add(a::IV, b::IV)::IV
    lo = setrounding(BigFloat, RoundDown) do; a.lo + b.lo; end
    hi = setrounding(BigFloat, RoundUp) do; a.hi + b.hi; end
    return IV(lo, hi)
end

function iv_sub(a::IV, b::IV)::IV
    lo = setrounding(BigFloat, RoundDown) do; a.lo - b.hi; end
    hi = setrounding(BigFloat, RoundUp) do; a.hi - b.lo; end
    return IV(lo, hi)
end

function iv_mul_pos(a::IV, b::IV)::IV
    (a.lo >= 0 && b.lo >= 0) || error("iv_mul_pos requires non-negative intervals")
    lo = setrounding(BigFloat, RoundDown) do; a.lo * b.lo; end
    hi = setrounding(BigFloat, RoundUp) do; a.hi * b.hi; end
    return IV(lo, hi)
end

function iv_div_pos(a::IV, b::IV)::IV
    (a.lo >= 0 && b.lo > 0) || error("iv_div_pos requires a >= 0, b > 0")
    lo = setrounding(BigFloat, RoundDown) do; a.lo / b.hi; end
    hi = setrounding(BigFloat, RoundUp) do; a.hi / b.lo; end
    return IV(lo, hi)
end

function iv_log(a::IV)::IV
    a.lo > 0 || error("iv_log requires strictly positive interval")
    lo = setrounding(BigFloat, RoundDown) do; log(a.lo); end
    hi = setrounding(BigFloat, RoundUp) do; log(a.hi); end
    return IV(lo, hi)
end

function verify_c31a_engine2(h::Int, b::Int, k::Int, J::Int,
                             z::Rational{BigInt}, lam::Rational{BigInt};
                             T_kl::Int=140, n_Z::Int=45, n_B::Int=40)
    h >= 2 || error("Require h >= 2")
    b == 2 * h - 1 || error("Require b = 2h - 1")
    k == b + 1 || error("Require k = b + 1")
    (0 <= J <= h - 1) || error("Require 0 <= J <= h - 1 (p_min >= h), got J=$J")
    (0 < z < 1//2) || error("Require 0 < z < 1/2")
    (0 < lam < 1) || error("Require 0 < lam < 1")

    r = (z * z) // (lam * (1 - z))
    q = z // r
    vs = q // (1 + z)
    (z < r < 1//2) || error("Require z < r < 1/2")
    (0 < q < 1) || error("Require 0 < q < 1")

    S_v = zero(Rational{BigInt})
    vp = one(Rational{BigInt})
    for _ in 1:J
        vp *= vs
        S_v += vp
    end
    theta = q * (q - (1 - q) * S_v)
    (0 < theta < 1) || error("Require 0 < theta < 1")
    H = (1 // (1 - r)) - (theta // (1 - z))
    H > 0 || error("Require H > 0")

    # Exact Eq. (9) verification for t = 0 .. 20
    A_neg = [1 // ((r * (1 + z)) ^ j) for j in 1:J]
    for t in 0:20
        lhs = zero(Rational{BigInt})
        for d in 0:(t + 1)
            lhs += (r ^ d) * (z ^ (t + 1 - d))
        end
        for j in 1:J
            lhs += A_neg[j] * (z ^ (t + 1 + j))
        end
        rhs = (r // (1 - q)) * (r ^ t) * (1 - theta * (q ^ t))
        lhs == rhs || error("Eq. (9) exact identity mismatch at t=$t")
    end

    g_of(t::Int) = (1 // (BigInt(1) << (t + 1))) // (((r ^ t) * (1 - theta * (q ^ t))) // H)

    # Single sign change check
    g0, g1, g2, g3 = g_of(0), g_of(1), g_of(2), g_of(3)
    (g0 < 1 && g1 < 1 && g2 < 1 && g3 > 1) || error("Single sign change f_0,f_1,f_2 < 0 < f_3 failed")

    max_t = max(n_Z + 5, J + n_B + 5)
    f_vals = [g_of(t) - 1 for t in 0:(max_t - 1)]
    for t in 3:(max_t - 1)
        f_vals[t + 1] > 0 || error("Expected f_$t > 0")
    end

    ratio_z2r = z // (2 * r)
    ratio_z2r < 1 || error("Require z/(2r) < 1")

    Z_lo = Dict{Int, Rational{BigInt}}()
    Z_hi = Dict{Int, Rational{BigInt}}()
    for m in (0, 1, 2)
        part = zero(Rational{BigInt})
        za = one(Rational{BigInt})
        for a in 0:(n_Z - 1)
            part += za * f_vals[m + a + 1]
            za *= z
        end
        rem_ub = (H // (2 * ((2 * r) ^ m) * (1 - theta))) * (ratio_z2r ^ n_Z) // (1 - ratio_z2r)
        Z_lo[m] = part
        Z_hi[m] = part + rem_ub
    end
    Z_hi[0] < 0 || error("Failed Z(0) < 0")
    Z_hi[1] < 0 || error("Failed Z(1) < 0")
    Z_lo[2] > 0 || error("Failed Z(2) > 0")

    c_ub = Dict(0 => -Z_lo[0], 1 => -Z_lo[1])
    min_eq12 = one(Rational{BigInt}) * 1000
    for m in 0:(J + 1)
        B0 = zero(Rational{BigInt})
        for i in 0:(n_B - 1)
            coeff = ((r ^ (i + 1)) - (z ^ (i + 1))) // (r - z)
            B0 += coeff * f_vals[m + i + 1]
        end
        C0 = zero(Rational{BigInt})
        for j in 1:J
            idx = m > j ? m - j : 0
            if haskey(c_ub, idx)
                C0 += (vs ^ j) * (z ^ (-min(j, m))) * c_ub[idx]
            end
        end
        marg = B0 - C0
        marg > 0 || error("Eq. (12) FAILED at m=$m")
        if marg < min_eq12
            min_eq12 = marg
        end
    end

    # ORTHOGONAL ROUTE B: Direct KL-divergence sum with hardware MPFR directed rounding!
    # Delta = sum_{t=0}^{T-1} P_t log(P_t/Q_t) + 2^{-T} log(H/2) + (T+1) 2^{-T} log(1/(2r)) + R_T
    # where 0 < R_T <= (theta / (1 - theta * q^T)) * (q/2)^T / (2 - q).
    kl_iv = IV(BigFloat(0), BigFloat(0))
    for t in 0:(T_kl - 1)
        pt = 1 // (BigInt(1) << (t + 1))
        gt = g_of(t)
        log_gt = iv_log(iv_from_rat(gt))
        pt_iv = iv_from_rat(pt)
        # P_t > 0, log(g_t) can be negative or positive: multiply carefully!
        lo = setrounding(BigFloat, RoundDown) do
            log_gt.lo >= 0 ? pt_iv.lo * log_gt.lo : pt_iv.hi * log_gt.lo
        end
        hi = setrounding(BigFloat, RoundUp) do
            log_gt.hi >= 0 ? pt_iv.hi * log_gt.hi : pt_iv.lo * log_gt.hi
        end
        kl_iv = iv_add(kl_iv, IV(lo, hi))
    end

    # Tail main terms: 2^{-T} * log(H/2) + (T+1) * 2^{-T} * log(1/(2r))
    pT = 1 // (BigInt(1) << T_kl)
    t1_log = iv_log(iv_from_rat(H // 2))
    pT_iv = iv_from_rat(pT)
    t1_lo = setrounding(BigFloat, RoundDown) do
        t1_log.lo >= 0 ? pT_iv.lo * t1_log.lo : pT_iv.hi * t1_log.lo
    end
    t1_hi = setrounding(BigFloat, RoundUp) do
        t1_log.hi >= 0 ? pT_iv.hi * t1_log.hi : pT_iv.lo * t1_log.hi
    end
    kl_iv = iv_add(kl_iv, IV(t1_lo, t1_hi))

    t2_log = iv_log(iv_from_rat(1 // (2 * r)))
    t2_c = iv_from_rat((T_kl + 1) * pT)
    kl_iv = iv_add(kl_iv, iv_mul_pos(t2_c, t2_log))

    # Remainder R_T in [0, (theta / (1 - theta * q^T)) * (q/2)^T / (2 - q)]
    rem_rat = (theta // (1 - theta * (q ^ T_kl))) * ((q // 2) ^ T_kl) // (2 - q)
    rem_iv = IV(BigFloat(0), iv_from_rat(rem_rat).hi)
    delta_iv = iv_add(kl_iv, rem_iv)
    delta_iv.lo > 0 || error("Delta lower bound must be > 0")

    # Compute UB = (-2*log(2z) - 2^{-k}*Delta) / (-log(lam))
    ln2z = iv_log(iv_from_rat(2 * z))
    lnlam = iv_log(iv_from_rat(lam))
    (ln2z.hi < 0 && lnlam.hi < 0) || error("Expected log(2z) < 0 and log(lam) < 0")

    neg_2ln2z = IV(
        setrounding(BigFloat, RoundDown) do; -BigFloat(2) * ln2z.hi; end,
        setrounding(BigFloat, RoundUp) do; -BigFloat(2) * ln2z.lo; end,
    )
    sc_k = iv_from_rat(1 // (BigInt(1) << k))
    scaled_delta = iv_mul_pos(sc_k, delta_iv)
    neg_N = iv_sub(neg_2ln2z, scaled_delta)
    neg_D = IV(-lnlam.hi, -lnlam.lo)
    ub_iv = iv_div_pos(neg_N, neg_D)

    return (delta=delta_iv, ub=ub_iv, min_eq12=min_eq12)
end

function main()
    t0 = time_ns()
    cert_path = joinpath(@__DIR__, "c31a_ub_cert.json")
    raw = read(cert_path)
    nbytes = length(raw)
    digest = bytes2hex(sha256(raw))
    txt = String(copy(raw))
    reject_json_floats(txt)

    println("========================================================================")
    println("C_31a UB DISJOINT ENGINE 2 VERIFIER (Julia Rational{BigInt} + 512b MPFR)")
    println("========================================================================")
    println("Certificate: c31a_ub_cert.json ($nbytes bytes)")
    println("SHA-256:     $digest")

    h = parse_json_int_field(txt, "h")
    b = parse_json_int_field(txt, "b")
    k = parse_json_int_field(txt, "k")
    J = parse_json_int_field(txt, "J")
    z = parse(BigInt, parse_json_str_field(txt, "z_num")) // parse(BigInt, parse_json_str_field(txt, "z_den"))
    lam = parse(BigInt, parse_json_str_field(txt, "lambda_num")) // parse(BigInt, parse_json_str_field(txt, "lambda_den"))
    prior_ub = parse(BigInt, parse_json_str_field(txt, "claimed_ub_num")) // parse(BigInt, parse_json_str_field(txt, "claimed_ub_den"))
    tight_ub = parse(BigInt, parse_json_str_field(txt, "tight_ub_num")) // parse(BigInt, parse_json_str_field(txt, "tight_ub_den"))

    println("\n[1/3] Verifying primary WR certificate (J=$J, orthogonal direct KL sum)...")
    res = verify_c31a_engine2(h, b, k, J, z, lam)
    d_lo_s = string(res.delta.lo)[1:min(34, end)]
    d_hi_s = string(res.delta.hi)[1:min(34, end)]
    u_lo_s = string(res.ub.lo)[1:min(34, end)]
    u_hi_s = string(res.ub.hi)[1:min(34, end)]
    println("  Delta_10 in [$d_lo_s, $d_hi_s]")
    println("  C_31a UB in [$u_lo_s, $u_hi_s]")
    tight_iv = iv_from_rat(tight_ub)
    prior_iv = iv_from_rat(prior_ub)
    res.ub.hi < tight_iv.lo || error("Certified ub.hi is NOT < tight_ub")
    tight_ub < prior_ub || error("tight_ub does NOT strictly beat prior_ub")
    println("  STRICT BEAT vs live [Gu2026]: PASS")

    println("\n[2/3] Positive calibration ([Gu2026] J=6)...")
    cal = verify_c31a_engine2(13, 25, 26, 6, z, lam)
    (cal.ub.lo > iv_from_rat(BigInt(82196291938286844) // BigInt(10)^17).hi &&
     cal.ub.hi < iv_from_rat(BigInt(82196291938286845) // BigInt(10)^17).lo) || error("Calibration J=6 mismatch")
    println("  Calib J=6: UB in [$(string(cal.ub.lo)[1:32]), $(string(cal.ub.hi)[1:32])]  [PASS]")

    println("\n[3/3] Hostile negative controls (4/4 must fail)...")
    controls = [
        ("J=11 violates Eq. (12)", () -> verify_c31a_engine2(13, 25, 26, 11, z, lam)),
        ("J=13 violates p_min >= h", () -> verify_c31a_engine2(13, 25, 26, 13, z, lam)),
        ("J=4 violates g_0 < 1", () -> verify_c31a_engine2(13, 25, 26, 4, z, lam)),
        ("Overclaimed UB rejected", () -> (res.ub.hi < iv_from_rat(tight_ub - 1//BigInt(10)^17).lo || error("Overclaimed UB rejected"))),
    ]
    for (idx, (lbl, fn)) in enumerate(controls)
        threw = false
        try
            fn()
        catch e
            threw = true
            println("  Control $idx/4 ($lbl): REJECTED ($(first(sprint(showerror, e), 70)))  [PASS]")
        end
        threw || error("Negative control $idx ($lbl) was NOT rejected")
    end

    dt_ms = (time_ns() - t0) / 1.0e6
    println("\nENGINE 2 VERDICT: PASS ($(round(dt_ms, digits=1)) ms, 0 @assert, 512-bit MPFR directed rounding)")
end

main()
