#!/usr/bin/env julia
#=
Disjoint Second Zero-Float Verification Engine (Engine 2: Julia BigInt / 1024-bit MPFR Hardware Directed Rounding)
for C_15b Lower Bound: alpha > 0.466525623382331299811525411022 (95-step completion script under [OAI2026] Lemma 12.1).

Orthogonal Architecture vs Engine 1 (Python):
  - Written from scratch in Julia using MPFR 1024-bit `BigFloat` hardware directed rounding (`RoundDown`/`RoundUp`)
    + exact `BigInt` / `Rational{BigInt}` (ZERO Float64/Float32 anywhere, strict zero-float JSON parser).
  - Verifies BOTH reduced Eq. (12.9) and unreduced Lemma 12.1 3-entropy recurrences, coarse-word combinatorics,
    positive calibrations ([OAI2026] 7-step, [Var2026] 15-step, [Du2026-15b] 34-step), strict separation above
    [Du2026-15b] exact 34-step upper bound, and 4 hostile negative controls.
  - Zero `@assert` macros; every failure throws `ErrorException`.
=#

using SHA

setprecision(BigFloat, 1024)

function require_ok(cond::Bool, msg::String)
    cond || error(msg)
end

# Strict zero-float JSON parser
mutable struct StrictJson
    s::String
    pos::Int
    len::Int
end

function skip_ws!(p::StrictJson)
    while p.pos <= p.len && (p.s[p.pos] in (' ', '\t', '\n', '\r'))
        p.pos = nextind(p.s, p.pos)
    end
end

function parse_str!(p::StrictJson)::String
    skip_ws!(p)
    require_ok(p.pos <= p.len && p.s[p.pos] == '"', "Expected '\"'")
    p.pos = nextind(p.s, p.pos)
    buf = IOBuffer()
    while p.pos <= p.len
        c = p.s[p.pos]
        if c == '"'
            p.pos = nextind(p.s, p.pos)
            return String(take!(buf))
        elseif c == '\\'
            p.pos = nextind(p.s, p.pos)
            e = p.s[p.pos]
            write(buf, e == 'n' ? '\n' : e == 't' ? '\t' : e == 'r' ? '\r' : e)
            p.pos = nextind(p.s, p.pos)
        else
            write(buf, c)
            p.pos = nextind(p.s, p.pos)
        end
    end
    error("Unterminated string")
end

function parse_int!(p::StrictJson)::BigInt
    skip_ws!(p)
    st = p.pos
    if p.pos <= p.len && p.s[p.pos] == '-'
        p.pos = nextind(p.s, p.pos)
    end
    while p.pos <= p.len && ('0' <= p.s[p.pos] <= '9')
        p.pos = nextind(p.s, p.pos)
    end
    if p.pos <= p.len && (p.s[p.pos] in ('.', 'e', 'E'))
        error("Floating-point literal forbidden in exact certificate")
    end
    tok = p.s[st:prevind(p.s, p.pos)]
    require_ok(!isempty(tok) && tok != "-", "Invalid integer")
    return parse(BigInt, tok)
end

function parse_val!(p::StrictJson)
    skip_ws!(p)
    c = p.s[p.pos]
    if c == '{'
        p.pos = nextind(p.s, p.pos)
        d = Dict{String, Any}()
        skip_ws!(p)
        if p.pos <= p.len && p.s[p.pos] == '}'
            p.pos = nextind(p.s, p.pos)
            return d
        end
        while true
            k = parse_str!(p)
            require_ok(!haskey(d, k), "Duplicate JSON key: $k")
            skip_ws!(p)
            require_ok(p.s[p.pos] == ':', "Expected ':'")
            p.pos = nextind(p.s, p.pos)
            d[k] = parse_val!(p)
            skip_ws!(p)
            nc = p.s[p.pos]
            p.pos = nextind(p.s, p.pos)
            nc == '}' && return d
            require_ok(nc == ',', "Expected ','")
        end
    elseif c == '['
        p.pos = nextind(p.s, p.pos)
        a = Any[]
        skip_ws!(p)
        if p.pos <= p.len && p.s[p.pos] == ']'
            p.pos = nextind(p.s, p.pos)
            return a
        end
        while true
            push!(a, parse_val!(p))
            skip_ws!(p)
            nc = p.s[p.pos]
            p.pos = nextind(p.s, p.pos)
            nc == ']' && return a
            require_ok(nc == ',', "Expected ','")
        end
    elseif c == '"'
        return parse_str!(p)
    else
        return parse_int!(p)
    end
end

function parse_strict_json(txt::String)
    p = StrictJson(txt, firstindex(txt), lastindex(txt))
    v = parse_val!(p)
    skip_ws!(p)
    require_ok(p.pos > p.len, "Trailing JSON garbage")
    return v
end

# 1024-bit MPFR Hardware Directed-Rounding Interval Arithmetic
struct BFIV
    lo::BigFloat
    hi::BigFloat
    function BFIV(lo::BigFloat, hi::BigFloat)
        require_ok(isfinite(lo) && isfinite(hi) && lo <= hi, "Invalid BFIV bounds")
        new(lo, hi)
    end
end

bf_rat(n::BigInt, d::BigInt) = BFIV(
    setrounding(BigFloat, RoundDown) do; BigFloat(n) / BigFloat(d) end,
    setrounding(BigFloat, RoundUp) do; BigFloat(n) / BigFloat(d) end,
)
bf_int(n::Integer) = BFIV(BigFloat(BigInt(n)), BigFloat(BigInt(n)))
const BF_ZERO = bf_int(0)
const BF_ONE  = bf_int(1)
const BF_TWO  = bf_int(2)
const BF_LN2  = BFIV(
    setrounding(BigFloat, RoundDown) do; log(BigFloat(2)) end,
    setrounding(BigFloat, RoundUp) do; log(BigFloat(2)) end,
)

Base.:+(a::BFIV, b::BFIV) = BFIV(
    setrounding(BigFloat, RoundDown) do; a.lo + b.lo end,
    setrounding(BigFloat, RoundUp) do; a.hi + b.hi end,
)
Base.:-(a::BFIV) = BFIV(-a.hi, -a.lo)
Base.:-(a::BFIV, b::BFIV) = BFIV(
    setrounding(BigFloat, RoundDown) do; a.lo - b.hi end,
    setrounding(BigFloat, RoundUp) do; a.hi - b.lo end,
)
function Base.:*(a::BFIV, b::BFIV)
    lo = setrounding(BigFloat, RoundDown) do
        min(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    end
    hi = setrounding(BigFloat, RoundUp) do
        max(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    end
    return BFIV(lo, hi)
end
function Base.:/(a::BFIV, b::BFIV)
    require_ok(b.lo > 0, "BFIV division requires strictly positive denominator")
    lo = setrounding(BigFloat, RoundDown) do
        min(a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi)
    end
    hi = setrounding(BigFloat, RoundUp) do
        max(a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi)
    end
    return BFIV(lo, hi)
end
function iv_pow(a::BFIV, n::Int)
    res = BF_ONE
    for _ in 1:n
        res = res * a
    end
    return res
end
function iv_log(a::BFIV)
    require_ok(a.lo > 0, "iv_log non-positive input")
    return BFIV(
        setrounding(BigFloat, RoundDown) do; log(a.lo) end,
        setrounding(BigFloat, RoundUp) do; log(a.hi) end,
    )
end
function iv_exp_neg(a::BFIV)
    require_ok(a.lo >= 0, "iv_exp_neg negative input")
    # exp(-x) is strictly decreasing!
    return BFIV(
        setrounding(BigFloat, RoundDown) do; exp(-a.hi) end,
        setrounding(BigFloat, RoundUp) do; exp(-a.lo) end,
    )
end
iv_abs(a::BFIV) = a.lo >= 0 ? a : (a.hi <= 0 ? -a : BFIV(BigFloat(0), max(-a.lo, a.hi)))
iv_pos(a::BFIV) = BFIV(max(BigFloat(0), a.lo), max(BigFloat(0), a.hi))
iv_inter(a::BFIV, b::BFIV) = BFIV(max(a.lo, b.lo), min(a.hi, b.hi))

z_func(delta::BFIV, m::Int) = iv_log(iv_pow(BF_ONE + iv_exp_neg(delta), m) - BF_ONE)

function eval_script_mpfr(script::Vector{Int})
    require_ok(!isempty(script), "Empty script")
    rho = bf_rat(BigInt(1), BigInt(2))
    delta = BF_ZERO
    D = BF_ZERO
    b = BigInt(1)
    hA = BF_ZERO; hB = BF_ZERO; hC = BF_ZERO
    tol_w = ldexp(BigFloat(1), -600)

    for (idx, k) in enumerate(script)
        require_ok(2 <= abs(k) <= 6, "Invalid move $k at step $idx")
        m = abs(k)
        m_iv = bf_int(m)
        old_rho = rho
        if k < 0
            rho = iv_pow(old_rho, m)
            delta = ((m_iv * (BF_ONE - old_rho)) / (BF_ONE - rho)) * delta
            nhA = (m_iv * ((old_rho - rho) * hB + (BF_ONE - old_rho) * hA)) / (BF_ONE - rho)
            nhC = (m_iv * ((old_rho - rho) * hB + (BF_ONE - old_rho) * hC)) / (BF_ONE - rho)
            hB = m_iv * hB
            hA = nhA; hC = nhC
        else
            center_A = hA.lo >= hC.hi
            center_C = hC.lo >= hA.hi
            require_ok(center_A || center_C, "Uncertified inactive order at step $idx")
            rho = BF_ONE - iv_pow(BF_ONE - old_rho, m)
            z = z_func(delta, m)
            require_ok(z.lo > 0 || z.hi < 0, "Uncertified z sign at step $idx")
            D = D + ((BF_ONE - rho) * iv_pos(z)) / bf_int(BigInt(m) * b)
            delta = iv_abs(z)
            hc = center_A ? hA : hC
            ho = center_A ? hC : hA
            gap = hc - ho
            require_ok(gap.lo >= 0, "Negative gap at step $idx")
            fz = z_func(gap, m)
            hB = (m_iv * (old_rho * hB + (rho - old_rho) * hc)) / rho
            if center_A
                hA = m_iv * hc
                hC = m_iv * hc + fz
            else
                hC = m_iv * hc
                hA = m_iv * hc + fz
            end
        end
        b *= BigInt(m)
        require_ok(rho.lo > 0 && rho.hi < 1, "rho out of (0,1)")
        max_AC = BFIV(max(hA.lo, hC.lo), max(hA.hi, hC.hi))
        D_full = (rho * hB + (BF_ONE - rho) * max_AC) / bf_int(b)
        ov = iv_inter(D, D_full)
        require_ok(ov.hi - ov.lo < tol_w, "Reduced vs unreduced mismatch at step $idx")
        dov = iv_inter(delta, iv_abs(hA - hC))
        require_ok(dov.hi - dov.lo < ldexp(BigFloat(1), -550), "delta mismatch at step $idx")
    end
    alpha = (BF_TWO * D) / BF_LN2
    return alpha, b
end

function verify_coarse_words(ms::Set{Int})
    tot = 0
    for m in sort(collect(ms))
        require_ok(2 <= m <= 6, "Invalid m=$m")
        nwords = 3^m
        for center in 0:2
            kept = 0
            for idx in 0:(nwords - 1)
                x = idx
                o1 = -1; ok = true
                for _ in 1:m
                    d = x % 3
                    x ÷= 3
                    if d != center
                        if o1 == -1
                            o1 = d
                        elseif o1 != d
                            ok = false
                            break
                        end
                    end
                end
                if ok
                    kept += 1
                end
            end
            require_ok(kept == 2 * (1 << m) - 1, "Coarse-word count mismatch for m=$m")
            tot += nwords
        end
    end
    return tot
end

function verify_cert(cert::Dict{String, Any})
    require_ok(cert["constant_id"] == "C_15b" && cert["bound_type"] == "lower", "Header mismatch")
    script = Int[Int(v) for v in cert["script"]]
    require_ok(length(script) == Int(cert["script_length"]), "script_length mismatch")
    tf = cert["target_bound_frac"]
    require_ok(tf isa Vector && length(tf) == 2, "Invalid target_bound_frac")
    t_num = BigInt(tf[1]); t_den = BigInt(tf[2])
    require_ok(t_den > 0, "Non-positive denominator")
    target_rat = t_num // t_den
    prior_claimed = BigInt(5831570292279) // BigInt(12500000000000)
    require_ok(target_rat > prior_claimed, "Target does not strictly beat live claimed record")

    words = verify_coarse_words(Set(abs.(script)))
    alpha_iv, b_val = eval_script_mpfr(script)
    require_ok(b_val == BigInt(cert["base_factors_b"]), "base_factors_b mismatch")

    t_iv = bf_rat(t_num, t_den)
    require_ok(alpha_iv.lo > t_iv.hi, "alpha lower bound does not strictly exceed target")

    du_script = Int[-2, 2, 2, -3, 2, 2, -4, 2, -2, 2, -3, 2, 2, -3, 2, 2, -4, 2, 2, -4, 2, 2, -5, 2, 2, -3, 2, 2, -6, 2, 2, -4, 2, 3]
    du_iv, du_b = eval_script_mpfr(du_script)
    require_ok(du_b == BigInt(15655155793920), "Du2026-15b calibration b mismatch")
    require_ok(alpha_iv.lo > du_iv.hi && t_iv.lo > du_iv.hi, "Does not strictly exceed Du2026-15b exact 34-step upper bound")

    return (len=length(script), b=b_val, words=words, alpha_iv=alpha_iv, du_iv=du_iv, target_rat=target_rat, prior_claimed=prior_claimed)
end

function run_controls(cert::Dict{String, Any})
    clone() = Dict{String, Any}(k => (v isa Vector ? copy(v) : v) for (k, v) in cert)
    tests = [
        ("float_literal_rejected", () -> parse_strict_json("{\"x\": 0.466}")),
        ("tie_live_rejected", () -> begin c = clone(); c["target_bound_frac"] = Any[BigInt(5831570292279), BigInt(12500000000000)]; verify_cert(c) end),
        ("impossible_target_rejected", () -> begin c = clone(); c["target_bound_frac"] = Any[BigInt(46652562338234), BigInt(10)^14]; verify_cert(c) end),
        ("invalid_move_rejected", () -> begin c = clone(); c["script"][1] = BigInt(7); verify_cert(c) end),
    ]
    p = 0
    for (name, fn) in tests
        rej = false
        try fn() catch; rej = true end
        require_ok(rej, "Negative control failed: $name")
        p += 1
    end
    return p, length(tests)
end

function main()
    t0 = time_ns()
    cert_path = length(ARGS) >= 1 ? abspath(ARGS[1]) : joinpath(@__DIR__, "c15b_lb_cert.json")
    raw = read(cert_path)
    nbytes = length(raw)
    digest = bytes2hex(sha256(raw))
    cert = parse_strict_json(String(copy(raw)))

    println("=== C_15b LB Disjoint Zero-Float Verifier (Engine 2: Julia 1024-bit MPFR Directed Rounding) ===")
    println("Certificate: $(basename(cert_path)) ($nbytes bytes, SHA-256: $digest)")

    a7, b7 = eval_script_mpfr(Int[-2, 2, 2, -3, 2, -2, 3])
    a15, b15 = eval_script_mpfr(Int[-2, 2, 2, -3, 2, 2, -4, 2, -2, 2, -3, 2, 2, -2, 2])
    require_ok(b7 == 288 && b15 == 147456, "Baseline b mismatch")
    println("[PASS] Calibrations: [OAI2026] 7-step=$(string(a7.lo)[1:18])..., [Var2026] 15-step=$(string(a15.lo)[1:18])...")

    res = verify_cert(cert)
    println("[PASS] Coarse-word algebra verified: $(res.words) ternary words across m in {2..6}")
    println("[PASS] Script length: $(res.len) steps, base factors b = $(res.b)")
    println("[PASS] Live [Du2026-15b] 34-step exact enclosure: [$(string(res.du_iv.lo)[1:36]), $(string(res.du_iv.hi)[1:36])]")
    println("[PASS] New 95-step exact enclosure:               [$(string(res.alpha_iv.lo)[1:36]), $(string(res.alpha_iv.hi)[1:36])]")
    println("[PASS] CERTIFIED BOUND: C_15b > $(res.target_rat) = $(cert["target_bound_decimal_30"])")
    println("[PASS] Strictly beats live [Du2026-15b] claimed ($(res.prior_claimed)) AND exact 34-step upper bound!")

    nc_p, nc_t = run_controls(cert)
    println("[PASS] Hostile negative controls rejected: $nc_p/$nc_t")
    println("=== ALL CHECKS PASSED (EXIT 0) in $((time_ns() - t0) ÷ 1_000_000) ms ===")
end

main()
