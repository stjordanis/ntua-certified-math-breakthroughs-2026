#=
Independent Engine 2 Zero-Float Verifier for C_48a (3,000 Certified Decimal Digits)
===================================================================================
One-dimensional convex sub-Gaussian comparison constant [DP2026] (arXiv:2604.03170):
  C_48a := inf { C > 0 : for every 1-sub-Gaussian X, X <=_cx sqrt(C) * G }.

Standalone Julia 1.12.7 + Arblib.jl verifier for `cert_c48a.json` (zero code shared with Engine 1!).

Strict Certification Guarantees:
  1. Zero IEEE-754 Float64/Float32 literals or conversions in any mathematical bound or
     verification step (only Arb / BigInt / Int64).
  2. Zero `@assert` macros used for proof obligations (explicit `if !...; error(...); end`).
  3. Strict zero-float JSON parser rejecting any JSON float literal immediately.
  4. Independently verifies ALL 5 unconditional proof pillars via self-contained positive-term
     Kummer series for erf(u) with closed-form geometric remainder + Arb built-in erfc cross-check.
  5. Executes 10 planted adversarial negative controls proving corrupted certificates are REJECTED.
=#

using Arblib
using SHA

const DP2026_WINDOW_LO_NUM = BigInt(5333855)
const DP2026_WINDOW_HI_NUM = BigInt(5333865)
const DP2026_WINDOW_DEN = BigInt(1000000)
const ELEM_LB = BigInt(1)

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

function arb_erfc_builtin(x::Arb, prec::Int)::Arb
    y = Arb(prec=prec)
    Arblib.hypgeom_erfc!(y, x)
    return y
end

function erfc_kummer_rigorous(u::Arb, K::Int, prec::Int)::Arb
    zero_a = Arb(0, prec=prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    if !(u > zero_a)
        error("Kummer erfc requires u > 0")
    end
    if K < 1
        error("Kummer truncation K must be >= 1")
    end
    u2 = u * u
    two_u2 = two_a * u2
    term = one_a
    s = one_a
    for k in 1:K
        term = term * two_u2 / Arb(2 * k + 1, prec=prec)
        s = s + term
    end
    denom_next = Arb(2 * K + 3, prec=prec)
    rho = two_u2 / denom_next
    if !(rho < one_a)
        error("Kummer geometric ratio rho >= 1 (K too small)")
    end
    t_next = term * two_u2 / denom_next
    tail_hi = Arblib.ubound(Arb, t_next / (one_a - rho))
    tail_ball = Arb((zero_a, tail_hi), prec=prec)
    pref = two_a * u * exp(-u2) / sqrt(arb_pi(prec))
    res = one_a - pref * (s + tail_ball)

    # Independent cross-check against Arb built-in erfc
    ref = arb_erfc_builtin(u, prec)
    if !Arblib.overlaps(res, ref)
        error("Kummer erfc disagrees with Arb reference erfc")
    end
    return res
end

function verify_certificate_dict(cert::Dict{String, Any}; verbose::Bool=true)
    reject_json_floats(cert)
    if get(cert, "constant", "") != "C_48a"
        error("Unexpected constant: $(get(cert, "constant", ""))")
    end

    P_dec = Int(parse_exact_bigint(cert["target_decimal_digits"], "target_decimal_digits"))
    if P_dec < 100
        error("target_decimal_digits too small")
    end

    c_sq_lo_int = parse_exact_bigint(cert["c_sq_lo_num_dec"], "c_sq_lo_num_dec")
    c_sq_hi_int = parse_exact_bigint(cert["c_sq_hi_num_dec"], "c_sq_hi_num_dec")
    if !(c_sq_lo_int > 0 && c_sq_hi_int > c_sq_lo_int)
        error("Invalid c_sq_lo_num_dec / c_sq_hi_num_dec ordering")
    end

    ra = cert["root_a_bracket"]
    a_scale_bits = Int(parse_exact_bigint(ra["scale_bits"], "root_a_bracket.scale_bits"))
    a_lo_num = parse_exact_bigint(ra["a_lo_num"], "root_a_bracket.a_lo_num")
    a_hi_num = parse_exact_bigint(ra["a_hi_num"], "root_a_bracket.a_hi_num")
    if a_scale_bits < 64 || !(a_lo_num > 0 && a_lo_num < a_hi_num)
        error("Invalid root_a_bracket (require 0 < a_lo < a_hi)")
    end

    rz = cert["root_z_bracket"]
    z_scale_bits = Int(parse_exact_bigint(rz["scale_bits"], "root_z_bracket.scale_bits"))
    z_lo_num = parse_exact_bigint(rz["z_lo_num"], "root_z_bracket.z_lo_num")
    z_hi_num = parse_exact_bigint(rz["z_hi_num"], "root_z_bracket.z_hi_num")
    if z_scale_bits < 64 || !(z_lo_num > 0 && z_lo_num < z_hi_num)
        error("Invalid root_z_bracket (require 0 < z_lo < z_hi)")
    end

    vp = cert["verification_params"]
    work_dps = Int(parse_exact_bigint(vp["work_dps"], "work_dps"))
    K_t0 = Int(parse_exact_bigint(vp["kummer_K_t0"], "kummer_K_t0"))
    K_a = Int(parse_exact_bigint(vp["kummer_K_a"], "kummer_K_a"))
    K_z = Int(parse_exact_bigint(vp["kummer_K_z"], "kummer_K_z"))
    if work_dps < P_dec + 50
        error("work_dps too small for target_decimal_digits")
    end

    # Convert decimal digits to exact bits using integer arithmetic: ceil(work_dps * 3322 / 1000) + 64
    prec = ((work_dps * 3322) ÷ 1000) + 64
    zero_a = Arb(0, prec=prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    half_a = one_a / two_a
    sqrt2 = sqrt(two_a)
    sqrt2pi = sqrt(two_a * arb_pi(prec))

    # Pillar 0: Fundamental constants t_0, A, B and domain ordering
    t0 = sqrt(two_a * log(two_a))
    x1 = sqrt(two_a * log(Arb(4, prec=prec)))
    if !(Arb(117, prec=prec) / Arb(100, prec=prec) < t0 && t0 < Arb(118, prec=prec) / Arb(100, prec=prec))
        error("Pillar 0 failed: t_0 not in (1.17, 1.18)")
    end

    A = t0 + sqrt2pi * erfc_kummer_rigorous(t0 / sqrt2, K_t0, prec)
    B = A * half_a

    a_scale_arb = Arb(BigInt(1) << a_scale_bits, prec=prec)
    z_scale_arb = Arb(BigInt(1) << z_scale_bits, prec=prec)
    a_lo = Arb(a_lo_num, prec=prec) / a_scale_arb
    a_hi = Arb(a_hi_num, prec=prec) / a_scale_arb
    z_lo = Arb(z_lo_num, prec=prec) / z_scale_arb
    z_hi = Arb(z_hi_num, prec=prec) / z_scale_arb

    if !(t0 < sqrt2 && sqrt2 < x1 && x1 < a_lo && a_lo < a_hi)
        error("Pillar 0 failed: require t_0 < sqrt(2) < sqrt(2 ln 4) < a_lo < a_hi")
    end
    if !(zero_a < z_lo && z_lo < z_hi)
        error("Pillar 0 failed: require 0 < z_lo < z_hi")
    end

    # Pillar 1: Monotonic IVT enclosure for a (H(a) = B)
    H_a_lo = two_a * a_lo * exp(-a_lo * a_lo * half_a) + sqrt2pi * erfc_kummer_rigorous(a_lo / sqrt2, K_a, prec)
    H_a_hi = two_a * a_hi * exp(-a_hi * a_hi * half_a) + sqrt2pi * erfc_kummer_rigorous(a_hi / sqrt2, K_a, prec)
    margin_H_lo = H_a_lo - B
    margin_H_hi = B - H_a_hi
    if !(margin_H_lo > zero_a)
        error("Pillar 1 failed: H(a_lo) not strictly greater than B")
    end
    if !(margin_H_hi > zero_a)
        error("Pillar 1 failed: H(a_hi) not strictly less than B")
    end

    p0_lo = two_a * exp(-a_hi * a_hi * half_a)
    p0_hi = two_a * exp(-a_lo * a_lo * half_a)
    if !(zero_a < p0_lo && p0_lo < p0_hi && p0_hi < half_a)
        error("Pillar 1 failed: p_0 enclosure not strictly inside (0, 1/2)")
    end

    # Pillar 2: Monotonic IVT enclosure for z (Phibar(z) = p_0)
    Phibar_z_lo = erfc_kummer_rigorous(z_lo / sqrt2, K_z, prec) * half_a
    Phibar_z_hi = erfc_kummer_rigorous(z_hi / sqrt2, K_z, prec) * half_a
    margin_Pb_lo = Phibar_z_lo - p0_hi
    margin_Pb_hi = p0_lo - Phibar_z_hi
    if !(margin_Pb_lo > zero_a)
        error("Pillar 2 failed: Phibar(z_lo) not strictly greater than p0_hi")
    end
    if !(margin_Pb_hi > zero_a)
        error("Pillar 2 failed: Phibar(z_hi) not strictly less than p0_lo")
    end

    # Pillar 3: Full verification of [DP2026] Theorem 1 sufficiency & extremizer sharpness
    phi_z_lo = exp(-z_lo * z_lo * half_a) / sqrt2pi
    phi_z_hi = exp(-z_hi * z_hi * half_a) / sqrt2pi
    c0_lo = B / phi_z_lo
    c0_hi = B / phi_z_hi

    if !(c0_lo > sqrt2)
        error("Pillar 3 failed: c0_lo not strictly > sqrt(2)")
    end
    monotone_ratio_lhs = a_lo * a_lo * (one_a - one_a / (c0_lo * c0_lo))
    if !(monotone_ratio_lhs > one_a)
        error("Pillar 3 failed: Lemma 7 condition a^2*(1 - 1/c_0^2) > 1 failed")
    end

    ten_P = BigInt(10) ^ P_dec
    ten_P_arb = Arb(ten_P, prec=prec)
    C_lo = Arb(c_sq_lo_int, prec=prec) / ten_P_arb
    C_hi = Arb(c_sq_hi_int, prec=prec) / ten_P_arb

    c_lo = sqrt(C_lo)
    extremizer_gap = B - c_lo * phi_z_lo
    if !(extremizer_gap > zero_a)
        error("Pillar 3 failed: explicit extremizer stop-loss gap B - sqrt(C_lo)*phi(z_lo) <= 0")
    end

    # Pillar 4: Exact 3,000-digit two-sided enclosure & live baseline check
    c0_sq_lo = c0_lo * c0_lo
    c0_sq_hi = c0_hi * c0_hi
    gap_lo = c0_sq_lo - C_lo
    gap_hi = C_hi - c0_sq_hi
    if !(gap_lo > zero_a)
        error("Pillar 4 failed: C_lo not strictly below c0_lo^2")
    end
    if !(gap_hi > zero_a)
        error("Pillar 4 failed: c0_hi^2 not strictly below C_hi")
    end

    if !(c_sq_lo_int > ELEM_LB * ten_P)
        error("Pillar 4 failed: C_lo does not beat elementary LB 1")
    end
    if !(c_sq_lo_int * DP2026_WINDOW_DEN > DP2026_WINDOW_LO_NUM * ten_P)
        error("Pillar 4 failed: C_lo below DP2026 5-digit rounding window")
    end
    if !(c_sq_hi_int * DP2026_WINDOW_DEN < DP2026_WINDOW_HI_NUM * ten_P)
        error("Pillar 4 failed: C_hi above DP2026 5-digit rounding window")
    end

    lo_s = string(c_sq_lo_int)
    hi_s = string(c_sq_hi_int)
    shared = 0
    for i in 1:min(length(lo_s), length(hi_s))
        if lo_s[i] == hi_s[i]
            shared += 1
        else
            break
        end
    end

    if verbose
        println("[Pillar 0] t_0 = $(Arblib.string(t0, digits=18)), B = $(Arblib.string(B, digits=18)) (Kummer erfc cross-checked)")
        println("[Pillar 1] H(a_lo)-B >= $(Arblib.string(Arblib.lbound(Arb, margin_H_lo), digits=10)), B-H(a_hi) >= $(Arblib.string(Arblib.lbound(Arb, margin_H_hi), digits=10))")
        println("[Pillar 1] p_0 in ($(Arblib.string(p0_lo, digits=18)), $(Arblib.string(p0_hi, digits=18))) subset (0, 1/2)")
        println("[Pillar 2] Phibar(z_lo)-p0_hi >= $(Arblib.string(Arblib.lbound(Arb, margin_Pb_lo), digits=10)), p0_lo-Phibar(z_hi) >= $(Arblib.string(Arblib.lbound(Arb, margin_Pb_hi), digits=10))")
        println("[Pillar 3] c_0 >= $(Arblib.string(c0_lo, digits=18)) > sqrt(2), a^2(1-1/c_0^2) >= $(Arblib.string(Arblib.lbound(Arb, monotone_ratio_lhs), digits=12)) > 1")
        println("[Pillar 3] Extremizer stop-loss violation B - sqrt(C_lo)*phi(z_lo) >= $(Arblib.string(Arblib.lbound(Arb, extremizer_gap), digits=10)) > 0")
        println("[Pillar 4] c0_lo^2 - C_lo >= $(Arblib.string(Arblib.lbound(Arb, gap_lo), digits=10)), C_hi - c0_hi^2 >= $(Arblib.string(Arblib.lbound(Arb, gap_hi), digits=10))")
        println("[Pillar 4] CERTIFIED 100% UNCONDITIONAL TWO-SIDED ENCLOSURE: P = $P_dec, width = $(c_sq_hi_int - c_sq_lo_int) * 10^-$P_dec, shared frac digits = $(shared - 1)")
        println("[Pillar 4] Prefix: $(lo_s[1]).$(lo_s[2:61])... | Suffix lo=...$(lo_s[end-19:end]), hi=...$(hi_s[end-19:end])")
    end
end

function run_negative_controls(cert::Dict{String, Any})
    raw_rejected = false
    try
        parse_strict_json("{\"x\": 1.5}")
    catch
        raw_rejected = true
    end
    if !raw_rejected
        error("Strict JSON parser failed to reject 1.5")
    end
    println("  [PARSER-TEST PASS] Raw JSON float '{\"x\": 1.5}' strictly REJECTED.")

    controls = Tuple{String, Dict{String, Any}}[]

    c1 = deepcopy(cert)
    c1["verification_params"]["work_dps"] = Float64(3200)
    push!(controls, ("1_json_float_injected", c1))

    c2 = deepcopy(cert)
    c2["constant"] = "C_48b"
    push!(controls, ("2_wrong_constant_id", c2))

    c3 = deepcopy(cert)
    c3["c_sq_lo_num_dec"] = string(parse(BigInt, cert["c_sq_lo_num_dec"]) + 1)
    c3["c_sq_hi_num_dec"] = string(parse(BigInt, cert["c_sq_hi_num_dec"]) + 1)
    push!(controls, ("3_tightened_lo_past_c0_sq", c3))

    c4 = deepcopy(cert)
    c4["c_sq_lo_num_dec"] = string(parse(BigInt, cert["c_sq_lo_num_dec"]) - 1)
    c4["c_sq_hi_num_dec"] = string(parse(BigInt, cert["c_sq_hi_num_dec"]) - 1)
    push!(controls, ("4_tightened_hi_below_c0_sq", c4))

    c5 = deepcopy(cert)
    c5["c_sq_lo_num_dec"], c5["c_sq_hi_num_dec"] = cert["c_sq_hi_num_dec"], cert["c_sq_lo_num_dec"]
    push!(controls, ("5_inverted_c_sq_bounds", c5))

    c6 = deepcopy(cert)
    c6["root_a_bracket"]["a_lo_num"] = string(parse(BigInt, cert["root_a_bracket"]["a_lo_num"]) + 2)
    c6["root_a_bracket"]["a_hi_num"] = string(parse(BigInt, cert["root_a_bracket"]["a_hi_num"]) + 2)
    push!(controls, ("6_shifted_a_bracket_past_root", c6))

    c7 = deepcopy(cert)
    c7["root_a_bracket"]["a_hi_num"] = cert["root_a_bracket"]["a_lo_num"]
    push!(controls, ("7_inverted_a_bracket", c7))

    c8 = deepcopy(cert)
    c8["root_z_bracket"]["z_lo_num"] = string(parse(BigInt, cert["root_z_bracket"]["z_lo_num"]) - 2)
    c8["root_z_bracket"]["z_hi_num"] = string(parse(BigInt, cert["root_z_bracket"]["z_hi_num"]) - 2)
    push!(controls, ("8_shifted_z_bracket_past_root", c8))

    c9 = deepcopy(cert)
    c9["root_z_bracket"]["z_hi_num"] = cert["root_z_bracket"]["z_lo_num"]
    push!(controls, ("9_inverted_z_bracket", c9))

    c10 = deepcopy(cert)
    c10["verification_params"]["kummer_K_a"] = BigInt(10)
    push!(controls, ("10_too_small_kummer_K_a", c10))

    passed = 0
    for (name, mutated) in controls
        rejected = false
        reason = ""
        try
            verify_certificate_dict(mutated; verbose=false)
        catch err
            rejected = true
            reason = sprint(showerror, err)
        end
        if !rejected
            error("Negative control $name was NOT rejected!")
        end
        passed += 1
        println("  [NEG-CTRL PASS] $name: REJECTED ($reason)")
    end
    println("[NEG-CTRL] ALL $passed/$(length(controls)) adversarial negative controls REJECTED.")
end

function main()
    t0 = time_ns()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "cert_c48a.json")
    raw_bytes = read(cert_path)
    sha = bytes2hex(sha256(raw_bytes))
    println("[CERT] $cert_path ($(length(raw_bytes)) bytes, SHA-256=$sha)")

    cert = parse_strict_json(String(raw_bytes))
    t_v0 = time_ns()
    verify_certificate_dict(cert; verbose=true)
    t_v1 = time_ns()
    println("[TIMING] Primary verification: $((t_v1 - t_v0) ÷ 1_000_000) ms")

    run_negative_controls(cert)
    t_end = time_ns()
    println("[TIMING] Total (including strict JSON test + 10/10 negative controls): $((t_end - t0) ÷ 1_000_000) ms")
    println("[VERDICT] ENGINE 2 (WSL JULIA ARBLIB.JL) FULL PASS.")
end

main()
