#=
Independent Engine 2 Zero-Float Verifier for C_83a (Wirsing Constant)
======================================================================
Standalone Julia + Arblib.jl verifier for `cert_c83a.json` (zero code shared with Engine 1!).

Strict Certification Guarantees:
  1. Zero IEEE-754 Float64/Float32 literals or conversions in any mathematical bound or
     verification step (only Arb / BigInt / Rational{BigInt} / Int64!).
  2. Zero `@assert` macros used for proof obligations (explicit `if !...; error(...); end`).
  3. Re-reads `cert_c83a.json` from disk, computes SHA-256, parses every integer as exact
     `BigInt` (rejecting any JSON float), independently builds the Wirsing positive operator V
     in shifted Taylor basis y = x - 1/2 using Arblib.ArbPoly and Arblib.zeta!, certifies:
       - Positivity h(1/2 + y) >= h_min > 0 on [-1/2, 1/2] across L subintervals.
       - Sup-norm residual bound eps = E1 + E2 + E3 via exact O(N log N) Cauchy/Hankel
         convolutions + Cauchy circle tail on |y| = Ry_num / Ry_den + geometric tail E3.
       - Strict Collatz-Wielandt bracketing:
         lo_num_dec / 10^P < mu_0 - eps / h_min <= C_83 <= mu_0 + eps / h_min < hi_num_dec / 10^P.
       - Strict two-sided nesting inside live [Tir2026-83a-v2] (604 shared digits).
  4. Executes 10 planted adversarial negative controls proving corrupted certificates are REJECTED.
=#

using Arblib
using SHA

# Minimal strict zero-float JSON parser (stdlib-only; rejects any float token immediately!)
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

const TIR2026_V2_PREFIX_604 = string(
    "30366300289873265859744812190155623311087735225365",
    "78951882454814672269952942469109843408119343636368",
    "11098272263710616938474614859745801316065265381818",
    "23787913244613989647642974095044629375949048702977",
    "28772511058335175922044472408659119650778105589295",
    "79186714752925653642591844121784234492057255294269",
    "10040657788006767324303643964013896927671340737822",
    "86711534915435462112848419717968616143405897758499",
    "10883150855441132114726744751359199277890841650339",
    "30626951545887882271890169391267356789089140566774",
    "66393309442112916016001570809341225012383657826987",
    "94276933974109683384661483509838944237508606311656",
    "8616"
)
const TIR2026_V2_LO_610 = parse(BigInt, TIR2026_V2_PREFIX_604 * "387914")
const TIR2026_V2_HI_610 = parse(BigInt, TIR2026_V2_PREFIX_604 * "546953")
const TIR2026_V2_P = 610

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

function make_arb_poly(coeffs::Vector{Arb}, prec::Int)::ArbPoly
    p = ArbPoly(prec=prec)
    for (i, c) in enumerate(coeffs)
        p[i - 1] = c
    end
    return p
end

function truncate_poly(p::ArbPoly, nterms::Int, prec::Int)::ArbPoly
    q = ArbPoly(prec=prec)
    m = min(length(p), nterms)
    for i in 0:(m - 1)
        q[i] = p[i]
    end
    return q
end

function arb_hurwitz_zeta(s::Int, a::Arb, prec::Int)::Arb
    res = Arb(prec=prec)
    s_arb = Arb(s, prec=prec)
    Arblib.hurwitz_zeta!(res, s_arb, a)
    return res
end

function taylor_shift_arb(P::ArbPoly, c::Arb, fact::Vector{Arb}, inv_fact::Vector{Arb}, prec::Int)::ArbPoly
    len = length(P)
    if len <= 1
        return P
    end
    N = len - 1
    A = ArbPoly(prec=prec)
    B = ArbPoly(prec=prec)
    cp = Arb(1, prec=prec)
    for j in 0:N
        A[N - j] = fact[j + 1] * P[j]
        B[j] = cp * inv_fact[j + 1]
        cp = cp * c
    end
    AB = A * B
    Q = ArbPoly(prec=prec)
    for k in 0:N
        Q[k] = AB[N - k] * inv_fact[k + 1]
    end
    return Q
end

function poly_integral_zero_at_neg_half(h_poly::ArbPoly, prec::Int)::ArbPoly
    H = ArbPoly(prec=prec)
    len = length(h_poly)
    for m in 0:(len - 1)
        H[m + 1] = h_poly[m] / Arb(m + 1, prec=prec)
    end
    neg_half = -Arb(1, prec=prec) / Arb(2, prec=prec)
    v0 = H(neg_half)
    H[0] = -v0
    return H
end

function poly_derivative(P::ArbPoly, prec::Int)::ArbPoly
    Q = ArbPoly(prec=prec)
    len = length(P)
    for m in 1:(len - 1)
        Q[m - 1] = P[m] * Arb(m, prec=prec)
    end
    return Q
end

function arb_lower_bound(x::Arb, prec::Int)::Arb
    return Arblib.lbound(Arb, x)
end

function arb_upper_bound(x::Arb, prec::Int)::Arb
    return Arblib.ubound(Arb, x)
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

function verify_cert_dict(cert::AbstractDict, cache::Dict)
    reject_json_floats(cert)
    if get(cert, "constant", "") != "C_83a"
        error("constant field must be C_83a")
    end

    D = Int(parse_exact_bigint(cert["D"], "D"))
    scale_bits = Int(parse_exact_bigint(cert["scale_bits"], "scale_bits"))
    K = Int(parse_exact_bigint(cert["K"], "K"))
    S_cert = Int(parse_exact_bigint(cert["S_cert"], "S_cert"))
    N_cert = Int(parse_exact_bigint(cert["N_cert"], "N_cert"))
    Ry_num = Int(parse_exact_bigint(cert["Ry_num"], "Ry_num"))
    Ry_den = Int(parse_exact_bigint(cert["Ry_den"], "Ry_den"))
    L = Int(parse_exact_bigint(cert["positivity_subintervals"], "positivity_subintervals"))
    P = Int(parse_exact_bigint(cert["decimal_places"], "decimal_places"))
    lo_int = parse_exact_bigint(cert["lo_num_dec"], "lo_num_dec")
    hi_int = parse_exact_bigint(cert["hi_num_dec"], "hi_num_dec")
    mu_num = parse_exact_bigint(cert["mu_num"], "mu_num")
    c_raw = cert["c_nums"]

    if !(c_raw isa AbstractVector) || length(c_raw) != D + 1
        error("c_nums length mismatch: expected $(D + 1)")
    end
    if D < 1 || scale_bits < 100 || K < 2 || S_cert < D + 2 || N_cert < D || L < 1 || P < 610
        error("Invalid structural parameters")
    end
    if !(Ry_den < 2 * Ry_num && Ry_num < Ry_den)
        error("Ry must strictly satisfy 1/2 < Ry < 1")
    end
    if !(lo_int > 0 && lo_int < hi_int)
        error("Require 0 < lo_num_dec < hi_num_dec")
    end

    c_nums = BigInt[parse_exact_bigint(c_raw[i], "c_nums[$(i-1)]") for i in 1:(D + 1)]

    # Working bit precision strictly above scale_bits + 450 bits
    prec = max(4100, scale_bits + 480)
    degM = N_cert + 1
    cache_key = (prec, N_cert, K, S_cert)

    if haskey(cache, cache_key)
        fact, inv_fact, xp1_poly, inv_fact_poly, k_data, v_poly = cache[cache_key]
    else
        M = degM + S_cert + 10
        fact = Vector{Arb}(undef, M)
        fact[1] = Arb(1, prec=prec)
        for i in 2:M
            fact[i] = fact[i - 1] * Arb(i - 1, prec=prec)
        end
        inv_fact = Vector{Arb}(undef, M)
        one_a = Arb(1, prec=prec)
        for i in 1:M
            inv_fact[i] = one_a / fact[i]
        end
        xp1_poly = ArbPoly(prec=prec)
        xp1_poly[0] = Arb(3, prec=prec) / Arb(2, prec=prec)
        xp1_poly[1] = one_a

        inv_fact_poly = ArbPoly(prec=prec)
        for j in 0:degM
            inv_fact_poly[j] = inv_fact[j + 1]
        end

        k_data = []
        half_a = Arb(1, prec=prec) / Arb(2, prec=prec)
        for k in 1:(K - 1)
            ak = Arb(2 * k + 1, prec=prec) / Arb(2, prec=prec)
            inv_ak = one_a / ak
            ck = inv_ak - half_a
            inv_ak1 = one_a / (ak + one_a)
            pref = ArbPoly(prec=prec)
            if k == 1
                p2 = inv_ak1
                for n in 0:degM
                    pref[n] = iseven(n) ? p2 : -p2
                    p2 = p2 * inv_ak1
                end
            else
                pf = ArbPoly(prec=prec)
                p1 = inv_ak
                p2 = inv_ak1
                for n in 0:degM
                    pf[n] = iseven(n) ? (p1 - p2) : (p2 - p1)
                    p1 = p1 * inv_ak
                    p2 = p2 * inv_ak1
                end
                pref = truncate_poly(xp1_poly * pf, degM + 1, prec)
            end
            inv_ak_pows = Vector{Arb}(undef, degM + 2)
            inv_ak_pows[1] = one_a
            for n in 1:(degM + 1)
                inv_ak_pows[n + 1] = inv_ak_pows[n] * inv_ak
            end
            push!(k_data, (ck, inv_ak_pows, pref))
        end

        aK = Arb(2 * K + 1, prec=prec) / Arb(2, prec=prec)
        max_m = degM + S_cert + 2
        v_poly = ArbPoly(prec=prec)
        for m in 2:max_m
            v_poly[m] = fact[m + 1] * arb_hurwitz_zeta(m + 1, aK, prec)
        end
        cache[cache_key] = (fact, inv_fact, xp1_poly, inv_fact_poly, k_data, v_poly)
    end

    # Exact dyadic conversion: val * 2^(-scale_bits) via ldexp!
    mu0 = Arb(mu_num, prec=prec)
    Arblib.mul_2exp!(mu0, mu0, -scale_bits)
    c_arbs = Vector{Arb}(undef, D + 1)
    h_poly = ArbPoly(prec=prec)
    for i in 0:D
        ci = Arb(c_nums[i + 1], prec=prec)
        Arblib.mul_2exp!(ci, ci, -scale_bits)
        c_arbs[i + 1] = ci
        h_poly[i] = ci
    end

    # 1. Positivity on [-1/2, 1/2] via L uniform intervals
    h_min = Arb(1000, prec=prec)
    for ell in 0:(L - 1)
        lo_iv = Arb(-L + 2 * ell, prec=prec) / Arb(2 * L, prec=prec)
        hi_iv = Arb(-L + 2 * ell + 2, prec=prec) / Arb(2 * L, prec=prec)
        iv = Arb((lo_iv, hi_iv), prec=prec)
        val = h_poly(iv)
        lv = arb_lower_bound(val, prec)
        if lv < h_min
            h_min = lv
        end
    end
    if !(h_min > Arb(0, prec=prec))
        error("Positivity failed: h_min = $h_min")
    end

    # 2. Antiderivative H_y(y) with H_y(-1/2) = 0
    H_y = poly_integral_zero_at_neg_half(h_poly, prec)

    # 3. Exact Taylor expansion of M_trunc(y) up to degree degM = N_cert + 1
    M_y = ArbPoly(prec=prec)
    for (ck, inv_ak_pows, pref) in k_data
        H_shift = taylor_shift_arb(H_y, ck, fact, inv_fact, prec)
        degH = length(H_shift) - 1
        rmax = min(degH, degM)
        A_p = ArbPoly(prec=prec)
        for r in 1:rmax
            A_p[r - 1] = H_shift[r] * inv_ak_pows[r + 1] * inv_fact[r]
        end
        conv = truncate_poly(A_p * inv_fact_poly, degM, prec)
        comp = ArbPoly(prec=prec)
        comp[0] = H_shift[0]
        for n in 1:degM
            term = inv_ak_pows[n + 1] * fact[n] * conv[n - 1]
            comp[n] = iseven(n) ? term : -term
        end
        M_y = M_y + truncate_poly(pref * comp, degM + 1, prec)
    end

    neg_half = -Arb(1, prec=prec) / Arb(2, prec=prec)
    H_0 = taylor_shift_arb(H_y, neg_half, fact, inv_fact, prec)
    degH0 = length(H_0) - 1
    if S_cert < degH0 + 1
        error("S_cert must be >= deg(H_0) + 1")
    end
    w = Vector{Arb}(undef, S_cert + 2)
    zero_a = Arb(0, prec=prec)
    w[1] = zero_a
    w[2] = degH0 >= 1 ? H_0[1] : zero_a
    for s in 3:(S_cert + 1)
        bs = (s - 1 <= degH0) ? H_0[s - 1] : zero_a
        w[s] = bs - w[s - 1]
    end
    # w_s in 1-based indexing: index s holds mathematical w_s for s = 2..S_cert+1!
    # Wait: double-check 1-based vs 2-based:
    # Mathematical: w_2 = H_0[1], w_s = H_0[s-1] - w_{s-1} for s >= 3.
    # Here w[2] = H_0[1], w[3] = H_0[2] - w[2], ..., w[S_cert+1] = H_0[S_cert] - w[S_cert]! EXACT!
    u_p = ArbPoly(prec=prec)
    for s in 2:S_cert
        u_p[S_cert - s] = w[s] * inv_fact[s + 1]
    end
    prod_p = u_p * v_poly
    g_p = ArbPoly(prec=prec)
    for n in 0:degM
        term = inv_fact[n + 1] * prod_p[S_cert + n]
        g_p[n] = iseven(n) ? term : -term
    end
    M_y = M_y + truncate_poly(xp1_poly * g_p, degM + 1, prec)

    Vh = truncate_poly(-poly_derivative(M_y, prec), N_cert + 1, prec)

    # 4. Rigorous residual E1 + E2 + E3 on y in [-1/2, 1/2]
    half_a = Arb(1, prec=prec) / Arb(2, prec=prec)
    E1 = zero_a
    p2 = Arb(1, prec=prec)
    for n in 0:N_cert
        cn = (n <= D) ? c_arbs[n + 1] : zero_a
        E1 = E1 + abs(Vh[n] - mu0 * cn) * p2
        p2 = p2 * half_a
    end

    Ry = Arb(Ry_num, prec=prec) / Arb(Ry_den, prec=prec)
    three_half = Arb(3, prec=prec) / Arb(2, prec=prec)
    five_half = Arb(5, prec=prec) / Arb(2, prec=prec)
    one_a = Arb(1, prec=prec)
    rho1 = one_a / (three_half - Ry) - half_a
    rho2 = half_a + one_a / (five_half - Ry)
    if !(rho1 > zero_a && rho2 > zero_a)
        error("Invalid Ry radius")
    end
    rho_t = (rho1 >= rho2) ? rho1 : rho2

    H_max = zero_a
    pr = one_a
    for m in 0:(length(H_y) - 1)
        H_max = H_max + abs(H_y[m]) * pr
        pr = pr * rho_t
    end
    B_M = (three_half + Ry) / (three_half - Ry) * H_max
    q = half_a / Ry
    if !(q > zero_a && q < one_a)
        error("q must lie in (0, 1)")
    end
    one_m_q_sq = (one_a - q) * (one_a - q)
    E2 = (B_M / Ry) * arb_pow_int(q, N_cert + 1, prec) * (Arb(N_cert + 2, prec=prec) - Arb(N_cert + 1, prec=prec) * q) / one_m_q_sq

    denom_K = Arb(K, prec=prec) + half_a - Ry
    B_delta = (three_half + Ry) / arb_pow_int(denom_K, S_cert + 1, prec) * abs(w[S_cert + 1])
    E3 = B_delta / (Ry * one_m_q_sq)

    eps = E1 + E2 + E3
    margin = eps / h_min
    c_lo = mu0 - margin
    c_hi = mu0 + margin

    if !(c_lo > zero_a && c_hi < one_a)
        error("Collatz-Wielandt condition 0 < c_lo <= c_hi < 1 failed")
    end

    tenP = arb_pow_int(Arb(10, prec=prec), P, prec)
    claimed_lo = Arb(lo_int, prec=prec) / tenP
    claimed_hi = Arb(hi_int, prec=prec) / tenP
    if !(claimed_lo < c_lo)
        error("Claimed lower bound NOT strictly below certified c_lo")
    end
    if !(c_hi < claimed_hi)
        error("Claimed upper bound NOT strictly above certified c_hi")
    end

    scale_diff = BigInt(10)^(P - TIR2026_V2_P)
    if !(lo_int > TIR2026_V2_LO_610 * scale_diff)
        error("Does NOT strictly beat [Tir2026-83a-v2] lower bound")
    end
    if !(hi_int < TIR2026_V2_HI_610 * scale_diff)
        error("Does NOT strictly beat [Tir2026-83a-v2] upper bound")
    end

    lo_s = lpad(string(lo_int), P, '0')
    hi_s = lpad(string(hi_int), P, '0')
    shared = 0
    while shared < P && lo_s[shared + 1] == hi_s[shared + 1]
        shared += 1
    end

    return (
        h_min = string(h_min),
        E1 = string(arb_upper_bound(E1, prec)),
        E2 = string(arb_upper_bound(E2, prec)),
        E3 = string(arb_upper_bound(E3, prec)),
        margin = string(arb_upper_bound(margin, prec)),
        shared = shared,
        width_int = hi_int - lo_int,
        P = P,
    )
end

function run_negative_controls(cert::AbstractDict, cache::Dict)
    tests = Tuple{String, Function}[
        ("1_json_float_injected", c -> (c["Ry_num"] = 49.0)),
        ("2_wrong_constant_id", c -> (c["constant"] = "C_84a")),
        ("3_tightened_lo_past_c_lo", c -> (c["lo_num_dec"] = string(parse(BigInt, c["lo_num_dec"]) + div(parse(BigInt, c["width_num_dec"]), 2) + 1))),
        ("4_tightened_hi_past_c_hi", c -> (c["hi_num_dec"] = string(parse(BigInt, c["hi_num_dec"]) - div(parse(BigInt, c["width_num_dec"]), 2) - 1))),
        ("5_inverted_bounds", c -> (tmp = c["lo_num_dec"]; c["lo_num_dec"] = c["hi_num_dec"]; c["hi_num_dec"] = tmp)),
        ("6_negated_h_fails_positivity", c -> (c["c_nums"] = [string(-parse(BigInt, x)) for x in c["c_nums"]])),
        ("7_perturbed_mu_0", c -> (c["mu_num"] = string(parse(BigInt, c["mu_num"]) + (BigInt(1) << (Int(c["scale_bits"]) - 100))))),
        ("8_perturbed_c_1", c -> (c["c_nums"][2] = string(parse(BigInt, c["c_nums"][2]) + (BigInt(1) << (Int(c["scale_bits"]) - 100))))),
        ("9_truncated_c_nums_length", c -> pop!(c["c_nums"])),
        ("10_invalid_Ry_ge_1", c -> (c["Ry_num"] = c["Ry_den"])),
    ]
    passed = 0
    for (name, mut) in tests
        bad = deepcopy(cert)
        mut(bad)
        rejected = false
        msg = ""
        try
            verify_cert_dict(bad, cache)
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
    return passed, length(tests)
end

function main()
    t0 = time_ns()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "cert_c83a.json")
    raw = read(cert_path)
    nbytes = length(raw)
    sha = bytes2hex(sha256(raw))
    cert = parse_strict_json(String(raw))
    println("[CERT LOAD] $cert_path ($nbytes bytes, SHA-256=$sha)")

    cache = Dict()
    tv = time_ns()
    res = verify_cert_dict(cert, cache)
    tv_ms = div(time_ns() - tv, 1_000_000)
    println("[ENGINE 2 JULIA ARBLIB VERIFY] PASS in $(tv_ms) ms")
    println("  h_min >= $(res.h_min)")
    println("  E1 <= $(res.E1)")
    println("  E2 <= $(res.E2)")
    println("  E3 <= $(res.E3)")
    println("  margin = eps/h_min <= $(res.margin)")
    println("  Shared certified decimal digits: $(res.shared) (width = $(res.width_int) * 10^(-$(res.P)))")
    println("  Strict nesting inside [Tir2026-83a-v2] (604 digits): PASS (BOTH endpoints strictly improved!)")

    println("\n[ADVERSARIAL NEGATIVE CONTROLS]")
    n_pass, n_tot = run_negative_controls(cert, cache)
    tot_ms = div(time_ns() - t0, 1_000_000)
    println("\n[SUMMARY] ENGINE 2 (Julia Arblib.jl) PASS | neg_controls=$(n_pass)/$(n_tot) | total=$(tot_ms) ms | sha256=$(sha)")
end

main()
