#=
Independent Engine 2 Zero-Float Verifier for C_55a (1,000 Certified Decimal Digits)
===================================================================================
Coefficient of the Acyclic Chromatic Index ([KLS2026], [Rex2026], [Feng2026-55a], [NW2026-55a]):
  C_55a := inf { c : chi'_a(G) <= c * Delta(G) + o(Delta(G)) for all simple graphs G }.

Standalone Julia 1.12.7 + Arblib.jl verifier for `cert_c55a.json` (zero code shared with Engine 1!).

Strict Certification Guarantees:
  1. Zero IEEE-754 Float64/Float32 literals or conversions in any mathematical bound or
     verification step (only Arb / BigInt / Int64).
  2. Zero `@assert` macros used for proof obligations (explicit `if !...; error(...); end`).
  3. Strict zero-float JSON parser rejecting any JSON float literal immediately.
  4. Independently verifies ALL 5 proof pillars: exact live dominance below [NW2026-55a],
     closed-form infinite tail (j > J, C_tail = 2) + exact integer combinatorial cross-check
     through n <= 17, complete backward multi-level coupled supersolution (j = J..2), exact
     rational j = 1 supersolution proving T(z0, A) <= y1 < inf, and companion exact [Rex2026]
     test cutoff lower obstruction at gamma_lb = gamma_ub - 10^(-1000).
  5. Executes 10 planted adversarial negative controls proving corrupted certificates are REJECTED.
=#

using Arblib
using SHA

const NW2026_UB_NUM = BigInt(1523883041916787)
const NW2026_UB_DEN = BigInt(500000000000000)
const FENG2026_UB_NUM = BigInt(3047766084)
const FENG2026_UB_DEN = BigInt(1000000000)
const KLS2026_UB_NUM = BigInt(3142)
const KLS2026_UB_DEN = BigInt(1000)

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

function arb_root4(x::Arb, prec::Int)::Arb
    return sqrt(sqrt(x))
end

function exact_tree_counts_crosscheck(N_max::Int)::BigInt
    counts = [Dict{Int, BigInt}() for _ in 1:N_max]
    multisets = [Dict{Int, Tuple{BigInt, BigInt}}() for _ in 1:N_max] # index d+1 stores degree d
    multisets[1][0] = (BigInt(1), BigInt(1))
    counts[1][0] = BigInt(1)

    for size in 1:2:N_max
        if size > 1
            pair_counts = Dict{Int, BigInt}()
            for left in 1:2:(size - 2)
                right = size - 1 - left
                for (li, lc) in counts[left], (ri, rc) in counts[right]
                    k = li + ri
                    pair_counts[k] = get(pair_counts, k, BigInt(0)) + lc * rc
                end
                if left == right
                    for (li, lc) in counts[left]
                        k = 2 * li
                        pair_counts[k] = get(pair_counts, k, BigInt(0)) + lc
                    end
                end
            end
            for (internal, (ord_c, alt_c)) in multisets[size] # degree size - 1
                num = ord_c + alt_c - get(pair_counts, internal, BigInt(0))
                if mod(num, 2) != 0
                    error("Combinatorial parity mismatch")
                end
                surv = div(num, 2)
                if surv > 0
                    counts[size][internal + 1] = surv
                end
            end
        end

        for (internal, cnt) in counts[size]
            max_k = div(N_max - 1, size)
            factors = [binomial(cnt + BigInt(k) - BigInt(1), BigInt(k)) for k in 0:max_k]
            for deg in (N_max - 1 - size):-1:0
                snap = collect(multisets[deg + 1])
                for (sub_i, (ord_c, alt_c)) in snap
                    for k in 1:div(N_max - 1 - deg, size)
                        tgt = multisets[deg + k * size + 1]
                        key = sub_i + k * internal
                        old_o, old_a = get(tgt, key, (BigInt(0), BigInt(0)))
                        fac = factors[k + 1]
                        sgn = isodd(k) ? BigInt(-1) : BigInt(1)
                        tgt[key] = (old_o + ord_c * fac, old_a + alt_c * fac * sgn)
                    end
                end
            end
        end
    end

    expected = Dict(
        1 => Dict(0 => BigInt(1)),
        5 => Dict(1 => BigInt(1)),
        7 => Dict(1 => BigInt(1)),
        9 => Dict(1 => BigInt(1), 2 => BigInt(1)),
        11 => Dict(1 => BigInt(1), 2 => BigInt(2)),
        13 => Dict(1 => BigInt(1), 2 => BigInt(3), 3 => BigInt(2)),
        15 => Dict(1 => BigInt(1), 2 => BigInt(4), 3 => BigInt(5)),
        17 => Dict(1 => BigInt(1), 2 => BigInt(5), 3 => BigInt(10), 4 => BigInt(4)),
    )
    for (sz, exp_row) in expected
        if sz <= N_max && counts[sz] != exp_row
            error("Pillar 1 failed: tree count mismatch at n=$sz")
        end
    end

    prec_c = 256
    zt = Arb(1, prec=prec_c) / Arb(10, prec=prec_c)
    wt = Arb(2, prec=prec_c)
    function eval_trunc(zv::Arb, wv::Arb)::Arb
        s = Arb(0, prec=prec_c)
        for sz in 1:N_max
            if !isempty(counts[sz])
                zp = zv^sz
                for (ic, cv) in counts[sz]
                    s = s + Arb(cv, prec=prec_c) * (wv^ic) * zp
                end
            end
        end
        return s
    end
    lhs = eval_trunc(zt, wt)
    sp = Arb(0, prec=prec_c)
    sm = Arb(0, prec=prec_c)
    for j in 1:N_max
        tj = eval_trunc(zt^j, wt^j)
        term = tj / Arb(j, prec=prec_c)
        sp = sp + term
        sm = iseven(j) ? (sm + term) : (sm - term)
    end
    t2 = eval_trunc(zt * zt, wt * wt)
    psi = (exp(sp) + exp(sm)) / Arb(2, prec=prec_c) - Arb(1, prec=prec_c) - (lhs * lhs + t2) / Arb(2, prec=prec_c)
    rhs = zt * (Arb(1, prec=prec_c) + wt * psi)
    if !(abs(lhs - rhs) < Arb(1, prec=prec_c) / Arb(BigInt(10)^15, prec=prec_c))
        error("Pillar 1 failed: Polya functional equation disagrees with combinatorial counts")
    end
    tot = BigInt(0)
    for row in counts
        for (_, v) in row; tot += v; end
    end
    return tot
end

function eval_tail_even_odd_c2(zj::Arb, Mj::Int, prec::Int)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    zero_a = Arb(0, prec=prec)
    m_o = max(3, Mj + 1)
    if iseven(m_o); m_o += 1; end
    m_e = max(4, Mj + 1)
    if isodd(m_e); m_e += 1; end
    zj2 = zj * zj
    denom_geom = one_a - zj2

    zo = zj^m_o
    rem_o = Arblib.ubound(Arb, two_a * zo * zj2 / (Arb(m_o + 2, prec=prec) * denom_geom))
    so_tail = two_a * zo / Arb(m_o, prec=prec) + Arb((zero_a, rem_o), prec=prec)

    ze = zj^m_e
    rem_e = Arblib.ubound(Arb, two_a * ze * zj2 / (Arb(m_e + 2, prec=prec) * denom_geom))
    se_tail = two_a * ze / Arb(m_e, prec=prec) + Arb((zero_a, rem_e), prec=prec)
    return se_tail, so_tail
end

function eval_E3_E4(x::Arb, K::Int, prec::Int)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    six_a = Arb(6, prec=prec)
    ax = Arb(Arblib.ubound(Arb, abs(x)), prec=prec)
    if !(ax < one_a / two_a)
        error("eval_E3_E4 requires |x| < 1/2")
    end
    s4 = Arb(0, prec=prec)
    fact = BigInt(24)
    xp = one_a
    for k in 0:(K - 1)
        s4 = s4 + xp / Arb(fact, prec=prec)
        xp = xp * x
        fact *= BigInt(k + 5)
    end
    rem4 = Arblib.ubound(Arb, (ax^K) / (Arb(fact, prec=prec) * (one_a - ax / Arb(K + 5, prec=prec))))
    x2 = x * x
    x3 = x2 * x
    E4 = (x2 * x2) * (s4 + Arb((-rem4, rem4), prec=prec))
    E3 = x3 / six_a + E4
    return E3, E4
end

function eval_psi_and_dpsi(u::Arb, p2::Arb, s_even::Arb, s_odd::Arb, j::Int, dps_j::Int, prec::Int)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    three_a = Arb(3, prec=prec)
    four_a = Arb(4, prec=prec)
    twelve_a = Arb(12, prec=prec)
    a = p2 / two_a + s_even + s_odd
    b = p2 / two_a + s_even - s_odd
    if j < 50
        ep = exp(u + a)
        em = exp(-u + b)
        psi = (ep + em) / two_a - one_a - (u * u + p2) / two_a
        dpsi = (ep - em) / two_a - u
        return psi, dpsi
    end
    K = j < 500 ? max(4, (dps_j ÷ 10) + 4) : max(4, (dps_j ÷ 100) + 2)
    E3p, E4p = eval_E3_E4(u + a, K, prec)
    E3m, E4m = eval_E3_E4(-u + b, K, prec)
    a2 = a * a
    b2 = b * b
    psi = (
        s_even
        + u * s_odd
        + (a2 + b2) / four_a
        + (three_a * u * u * (a + b) + three_a * u * (a2 - b2) + a2 * a + b2 * b) / twelve_a
        + (E4p + E4m) / two_a
    )
    dpsi = s_odd + u * (a + b) / two_a + (a2 - b2) / four_a + (E3p - E3m) / two_a
    return psi, dpsi
end

function eval_tail_sums_c2(zj::Arb, Mj::Int, prec::Int)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    zero_a = Arb(0, prec=prec)
    m_cur = Mj + 1
    zcur = zj^m_cur
    rem_cap = Arblib.ubound(Arb, two_a * zcur * zj / (Arb(m_cur + 1, prec=prec) * (one_a - zj)))
    first_term = two_a * zcur / Arb(m_cur, prec=prec)
    sp_tail = first_term + Arb((zero_a, rem_cap), prec=prec)
    sm_tail = iseven(m_cur) ? (first_term + Arb((-rem_cap, zero_a), prec=prec)) : (-first_term + Arb((zero_a, rem_cap), prec=prec))
    return sp_tail, sm_tail
end

function certify_backward_supersolution(z0::Arb, A::Arb, J::Int, base_dps::Int)
    y_bar = Vector{Arb}(undef, J)
    min_rel_slack = Arb(1000, prec=128)

    for j in J:-1:2
        dps_j = max(40, base_dps - ((210 * j) ÷ 1000))
        prec_j = dps_to_bits(dps_j)
        zero_a = Arb(0, prec=prec_j)
        one_a = Arb(1, prec=prec_j)
        two_a = Arb(2, prec=prec_j)
        zj = Arb(z0, prec=prec_j)^j
        Aj = Arb(A, prec=prec_j)^j
        Mj = J ÷ j

        p2 = (2 * j <= J) ? Arb(y_bar[2 * j], prec=prec_j) : (two_a * zj * zj)
        s_even = zero_a
        s_odd = zero_a
        for m in 3:Mj
            term = Arb(y_bar[m * j], prec=prec_j) / Arb(m, prec=prec_j)
            if iseven(m)
                s_even = s_even + term
            else
                s_odd = s_odd + term
            end
        end
        se_t, so_t = eval_tail_even_odd_c2(zj, Mj, prec_j)
        s_even = s_even + se_t
        s_odd = s_odd + so_t

        u = zj
        tol = one_a / Arb(BigInt(10)^(dps_j - 8), prec=prec_j)
        for _ in 1:12
            psi, dpsi = eval_psi_and_dpsi(u, p2, s_even, s_odd, j, dps_j, prec_j)
            f = u - zj * (one_a + Aj * psi)
            df = one_a - zj * Aj * dpsi
            step = f / df
            u = Arb(Arblib.midpoint(Arb, u - step), prec=prec_j)
            if abs(step) < tol; break; end
        end

        rel_bump = one_a / Arb(BigInt(10)^(dps_j - 16), prec=prec_j)
        y_cand = Arb(Arblib.ubound(Arb, u * (one_a + rel_bump)), prec=prec_j)

        psi_c, dpsi_c = eval_psi_and_dpsi(y_cand, p2, s_even, s_odd, j, dps_j, prec_j)
        slack = y_cand - zj * (one_a + Aj * psi_c)
        slope = zj * Aj * dpsi_c
        if !(y_cand > zero_a && slack > zero_a && slope < one_a)
            error("Pillar 2 failed: backward supersolution check failed at j=$j")
        end

        rel_s = Arb(Arblib.lbound(Arb, slack / y_cand), prec=128)
        if rel_s < min_rel_slack; min_rel_slack = rel_s; end
        y_bar[j] = y_cand
    end

    return y_bar, min_rel_slack
end

function certify_backward_subsolution(q_L::Arb, a_L::Arb, J::Int, base_dps::Int)
    y_hi = Vector{Arb}(undef, J)
    y_lo = Vector{Arb}(undef, J)

    for j in J:-1:2
        dps_j = max(40, base_dps - ((210 * j) ÷ 1000))
        prec_j = dps_to_bits(dps_j)
        zero_a = Arb(0, prec=prec_j)
        one_a = Arb(1, prec=prec_j)
        two_a = Arb(2, prec=prec_j)
        zj = Arb(q_L, prec=prec_j)^j
        Aj = Arb(a_L, prec=prec_j)^j
        Mj = J ÷ j

        p2_u = (2 * j <= J) ? Arb(y_hi[2 * j], prec=prec_j) : (two_a * zj * zj)
        p2_l = (2 * j <= J) ? Arb(y_lo[2 * j], prec=prec_j) : zero_a
        se_u = zero_a
        so_u = zero_a
        se_l = zero_a
        so_l = zero_a
        for m in 3:Mj
            m_a = Arb(m, prec=prec_j)
            tu = Arb(y_hi[m * j], prec=prec_j) / m_a
            tl = Arb(y_lo[m * j], prec=prec_j) / m_a
            if iseven(m)
                se_u = se_u + tu
                se_l = se_l + tl
            else
                so_u = so_u + tu
                so_l = so_l + tl
            end
        end
        se_t, so_t = eval_tail_even_odd_c2(zj, Mj, prec_j)
        se_u = se_u + se_t
        so_u = so_u + so_t

        u_l = zj
        tol = one_a / Arb(BigInt(10)^(dps_j - 8), prec=prec_j)
        for _ in 1:12
            psi, dpsi = eval_psi_and_dpsi(u_l, p2_l, se_l, so_l, j, dps_j, prec_j)
            f = u_l - zj * (one_a + Aj * psi)
            df = one_a - zj * Aj * dpsi
            step = f / df
            u_l = Arb(Arblib.midpoint(Arb, u_l - step), prec=prec_j)
            if abs(step) < tol; break; end
        end

        u_u = u_l
        for _ in 1:4
            psi, dpsi = eval_psi_and_dpsi(u_u, p2_u, se_u, so_u, j, dps_j, prec_j)
            f = u_u - zj * (one_a + Aj * psi)
            df = one_a - zj * Aj * dpsi
            step = f / df
            u_u = Arb(Arblib.midpoint(Arb, u_u - step), prec=prec_j)
            if abs(step) < tol; break; end
        end

        rel_bump = one_a / Arb(BigInt(10)^(dps_j - 16), prec=prec_j)
        y_u = Arb(Arblib.ubound(Arb, u_u * (one_a + rel_bump)), prec=prec_j)
        y_l = Arb(Arblib.lbound(Arb, u_l * (one_a - rel_bump)), prec=prec_j)

        psi_u, dpsi_u = eval_psi_and_dpsi(y_u, p2_u, se_u, so_u, j, dps_j, prec_j)
        if !(y_u > zero_a && y_u - zj * (one_a + Aj * psi_u) > zero_a && zj * Aj * dpsi_u < one_a)
            error("Pillar 4 failed: upper contraction check failed at j=$j")
        end

        psi_l, _ = eval_psi_and_dpsi(y_l, p2_l, se_l, so_l, j, dps_j, prec_j)
        if !(y_l > zero_a && y_l < y_u && zj * (one_a + Aj * psi_l) - y_l > zero_a)
            error("Pillar 4 failed: strict subsolution check failed at j=$j")
        end

        y_hi[j] = y_u
        y_lo[j] = y_l
    end

    return y_lo
end

function verify_certificate_dict(cert::Dict{String, Any}; verbose::Bool=true)
    reject_json_floats(cert)
    if get(cert, "constant", "") != "C_55a"
        error("Unexpected constant: $(get(cert, "constant", ""))")
    end

    P_dec = Int(parse_exact_bigint(cert["target_decimal_digits"], "target_decimal_digits"))
    if P_dec < 100; error("target_decimal_digits too small"); end

    gamma_ub_int = parse_exact_bigint(cert["gamma_ub_num_dec"], "gamma_ub_num_dec")
    gamma_lb_int = parse_exact_bigint(cert["gamma_lb_num_dec"], "gamma_lb_num_dec")
    c55_ub_int = parse_exact_bigint(cert["c55_ub_num_dec"], "c55_ub_num_dec")
    c55_lb_int = parse_exact_bigint(cert["c55_lb_cutoff_num_dec"], "c55_lb_cutoff_num_dec")

    ten_P = BigInt(10)^P_dec
    if !(gamma_lb_int > 0 && gamma_ub_int > gamma_lb_int)
        error("Invalid gamma_lb / gamma_ub ordering")
    end
    if c55_ub_int != 2 * ten_P + gamma_ub_int || c55_lb_int != 2 * ten_P + gamma_lb_int
        error("c55_ub / c55_lb_cutoff inconsistent with 2 + gamma")
    end

    if !(c55_ub_int * NW2026_UB_DEN < NW2026_UB_NUM * ten_P)
        error("Pillar 0 failed: c55_ub does not strictly improve live [NW2026-55a]")
    end
    if !(c55_ub_int * FENG2026_UB_DEN < FENG2026_UB_NUM * ten_P)
        error("Pillar 0 failed: c55_ub does not strictly improve [Feng2026-55a]")
    end
    if !(c55_ub_int * KLS2026_UB_DEN < KLS2026_UB_NUM * ten_P)
        error("Pillar 0 failed: c55_ub does not strictly improve [KLS2026]")
    end

    sw = cert["supersolution_witness"]
    w_exp = Int(parse_exact_bigint(sw["witness_dec_exp"], "witness_dec_exp"))
    z0_int = parse_exact_bigint(sw["z0_num_dec"], "z0_num_dec")
    A_int = parse_exact_bigint(sw["A_num_dec"], "A_num_dec")
    y1_int = parse_exact_bigint(sw["y1_num_dec"], "y1_num_dec")
    tail_C = Int(parse_exact_bigint(sw["tail_C"], "tail_C"))
    if tail_C != 2; error("Only tail_C = 2 certified"); end
    if w_exp < P_dec || z0_int <= 0 || A_int <= 0 || y1_int <= 0
        error("Invalid supersolution_witness parameters")
    end

    lw = cert["lower_obstruction_witness"]
    u_exp = Int(parse_exact_bigint(lw["u_bracket_dec_exp"], "u_bracket_dec_exp"))
    u_lo_int = parse_exact_bigint(lw["u_lo_num_dec"], "u_lo_num_dec")
    u_hi_int = parse_exact_bigint(lw["u_hi_num_dec"], "u_hi_num_dec")
    if u_exp < 50 || !(u_lo_int > 0 && u_hi_int > u_lo_int)
        error("Invalid lower_obstruction_witness bracket")
    end

    vp = cert["verification_params"]
    work_dps = Int(parse_exact_bigint(vp["work_dps"], "work_dps"))
    J = Int(parse_exact_bigint(vp["cutoff_J"], "cutoff_J"))
    comb_N = Int(parse_exact_bigint(vp["comb_crosscheck_N"], "comb_crosscheck_N"))
    if work_dps < P_dec + 40; error("work_dps too small"); end
    if J < 100; error("cutoff_J too small"); end
    if comb_N < 13; error("comb_crosscheck_N too small"); end

    total_comb_trees = exact_tree_counts_crosscheck(comb_N)

    prec = dps_to_bits(work_dps)
    zero_a = Arb(0, prec=prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    five_a = Arb(5, prec=prec)
    ten_P_arb = Arb(ten_P, prec=prec)
    ten_w_arb = Arb(BigInt(10)^w_exp, prec=prec)

    gamma_ub = Arb(gamma_ub_int, prec=prec) / ten_P_arb
    gamma_lb = Arb(gamma_lb_int, prec=prec) / ten_P_arb
    z0 = Arb(z0_int, prec=prec) / ten_w_arb
    A = Arb(A_int, prec=prec) / ten_w_arb
    y1 = Arb(y1_int, prec=prec) / ten_w_arb

    q_ub = one_a - exp(-one_a / gamma_ub)
    a_ub = one_a / (gamma_ub * q_ub)
    z0_gap = z0 - q_ub
    A_gap = A - a_ub
    if !(z0_gap > zero_a && z0 < one_a)
        error("Pillar 0 failed: require q(gamma_ub) < z0 < 1")
    end
    if !(A_gap > zero_a && A > one_a)
        error("Pillar 0 failed: require A > max(1, 1/(gamma_ub * q(gamma_ub)))")
    end

    r = arb_root4(A, prec) * z0
    if !(zero_a < r && r < one_a)
        error("Pillar 0 failed: require 0 < r < 1")
    end

    # Pillar 1b: Infinite tail (j > J, C_tail = 2)
    tail_ratio = five_a * (r^(4 * (J + 1))) / ((one_a - z0^(2 * (J + 1)))^2)
    if !(tail_ratio < one_a)
        error("Pillar 1 failed: infinite tail ratio >= 1")
    end

    # Pillar 2: Backward multi-level supersolution (j = J .. 2)
    y_bar, min_rel_slack = certify_backward_supersolution(z0, A, J, work_dps)

    # Pillar 3: Exact rational j = 1 supersolution
    s_p1 = zero_a
    s_m1 = zero_a
    for m in 2:J
        term = Arb(y_bar[m], prec=prec) / Arb(m, prec=prec)
        s_p1 = s_p1 + term
        s_m1 = iseven(m) ? (s_m1 + term) : (s_m1 - term)
    end
    sp_t1, sm_t1 = eval_tail_sums_c2(z0, J, prec)
    s_p1 = s_p1 + sp_t1
    s_m1 = s_m1 + sm_t1
    p2_1 = Arb(y_bar[2], prec=prec)

    ep1 = exp(y1 + s_p1)
    em1 = exp(-y1 + s_m1)
    psi1 = (ep1 + em1) / two_a - one_a - (y1 * y1 + p2_1) / two_a
    margin_j1 = y1 - z0 * (one_a + A * psi1)
    if !(margin_j1 > zero_a)
        error("Pillar 3 failed: j=1 supersolution inequality y1 > z0*(1 + A*Psi) failed")
    end

    # Pillar 4: Companion exact lower obstruction at gamma_lb
    q_lb = one_a - exp(-one_a / gamma_lb)
    a_lb = one_a / (gamma_lb * q_lb)
    r_lb = arb_root4(a_lb, prec) * q_lb
    if !(zero_a < r_lb && r_lb < one_a); error("Pillar 4 failed: r_lb not in (0,1)"); end
    tail_ratio_lb = five_a * (r_lb^(4 * (J + 1))) / ((one_a - q_lb^(2 * (J + 1)))^2)
    if !(tail_ratio_lb < one_a); error("Pillar 4 failed: lower-branch infinite tail ratio >= 1"); end

    y_lo = certify_backward_subsolution(q_lb, a_lb, J, work_dps)

    sp_l1 = zero_a
    sm_l1 = zero_a
    for m in 2:J
        term = Arb(y_lo[m], prec=prec) / Arb(m, prec=prec)
        sp_l1 = sp_l1 + term
        sm_l1 = iseven(m) ? (sm_l1 + term) : (sm_l1 - term)
    end
    p2_l1 = Arb(y_lo[2], prec=prec)

    if !(sp_l1 + sm_l1 > zero_a)
        error("Pillar 4 failed: strict concavity S_+ + S_- > 0 failed")
    end

    ten_u_arb = Arb(BigInt(10)^u_exp, prec=prec)
    u_lo = Arb(u_lo_int, prec=prec) / ten_u_arb
    u_hi = Arb(u_hi_int, prec=prec) / ten_u_arb

    ep_lo = exp(u_lo + sp_l1)
    em_lo = exp(-u_lo + sm_l1)
    h_lo = u_lo - q_lb * (one_a + a_lb * ((ep_lo + em_lo) / two_a - one_a - (u_lo * u_lo + p2_l1) / two_a))
    hp_lo = one_a - q_lb * a_lb * ((ep_lo - em_lo) / two_a - u_lo)

    ep_hi = exp(u_hi + sp_l1)
    em_hi = exp(-u_hi + sm_l1)
    hp_hi = one_a - q_lb * a_lb * ((ep_hi - em_hi) / two_a - u_hi)

    if !(hp_lo > zero_a && hp_hi < zero_a)
        error("Pillar 4 failed: saddle maximizer not bracketed by h'(u_lo) > 0 > h'(u_hi)")
    end
    h_max_ub = h_lo + (u_hi - u_lo) * hp_lo
    if !(h_max_ub < zero_a)
        error("Pillar 4 failed: concave upper bound max h(u) not strictly < 0")
    end

    if verbose
        live_gain = Arb(NW2026_UB_NUM, prec=256) / Arb(NW2026_UB_DEN, prec=256) - Arb(c55_ub_int, prec=256) / Arb(ten_P, prec=256)
        s_ub = string(c55_ub_int)
        s_lb = string(c55_lb_int)
        shared = 0
        for (a_ch, b_ch) in zip(s_ub, s_lb)
            if a_ch == b_ch; shared += 1; else; break; end
        end
        println("  [Pillar 0] Params & Live Dominance PASS: z0-q >= $(fmt_arb(Arblib.lbound(Arb, z0_gap))), A-a >= $(fmt_arb(Arblib.lbound(Arb, A_gap))), r <= $(fmt_arb(Arblib.ubound(Arb, r)))")
        println("             [NW2026-55a] - c55_ub = $(fmt_arb(live_gain)) (+$(P_dec - 17) new certified digits)")
        println("  [Pillar 1] Infinite Tail (j > $J, C=2) PASS: ratio <= $(fmt_arb(Arblib.ubound(Arb, tail_ratio))) < 1 | Comb n<=$comb_N: $total_comb_trees trees PASS")
        println("  [Pillar 2] Backward Multi-Level Supersolution (j=$J..2) PASS: min rel slack >= $(fmt_arb(min_rel_slack))")
        println("  [Pillar 3] Exact j=1 Supersolution PASS: margin_j1 >= $(fmt_arb(Arblib.lbound(Arb, margin_j1))) > 0 => T(z0,A) <= y1 < inf")
        println("  [Pillar 4] Exact [Rex2026] Cutoff Lower Obstruction PASS: max h(u) <= $(fmt_arb(Arblib.ubound(Arb, h_max_ub))) < 0")
        println("             width = $(gamma_ub_int - gamma_lb_int) * 10^(-$P_dec), shared digits = $shared ($(shared - 1) frac)")
        println("             prefix = $(s_ub[1]).$(s_ub[2:61])... | suffix lb/ub = ...$(s_lb[end-19:end]) / ...$(s_ub[end-19:end])")
    end
    return true
end

function run_negative_controls(cert::Dict{String, Any})
    controls = Tuple{String, Any}[]
    push!(controls, ("1_json_float_injected", "RAW_FLOAT"))

    c2 = deepcopy(cert); c2["constant"] = "C_55b"
    push!(controls, ("2_wrong_constant_id", c2))

    c3 = deepcopy(cert)
    c3["gamma_ub_num_dec"] = string(parse_exact_bigint(cert["gamma_ub_num_dec"], "gub") - 1)
    c3["gamma_lb_num_dec"] = string(parse_exact_bigint(cert["gamma_lb_num_dec"], "glb") - 1)
    c3["c55_ub_num_dec"] = string(parse_exact_bigint(cert["c55_ub_num_dec"], "cub") - 1)
    c3["c55_lb_cutoff_num_dec"] = string(parse_exact_bigint(cert["c55_lb_cutoff_num_dec"], "clb") - 1)
    push!(controls, ("3_gamma_ub_pushed_below_cutoff_fails_z0_gt_q", c3))

    c4 = deepcopy(cert)
    c4["supersolution_witness"]["z0_num_dec"] = string(parse_exact_bigint(cert["supersolution_witness"]["z0_num_dec"], "z0") - BigInt(10)^15)
    push!(controls, ("4_z0_below_q_rejected", c4))

    c5 = deepcopy(cert)
    c5["supersolution_witness"]["A_num_dec"] = string(parse_exact_bigint(cert["supersolution_witness"]["A_num_dec"], "A") - BigInt(10)^15)
    push!(controls, ("5_A_below_a_rejected", c5))

    c6 = deepcopy(cert)
    c6["supersolution_witness"]["y1_num_dec"] = string(parse_exact_bigint(cert["supersolution_witness"]["y1_num_dec"], "y1") + BigInt(10)^550)
    push!(controls, ("6_y1_perturbed_fails_j1_supersolution", c6))

    c7 = deepcopy(cert)
    c7["supersolution_witness"]["z0_num_dec"] = string(parse_exact_bigint(cert["supersolution_witness"]["z0_num_dec"], "z0") + BigInt(10)^22)
    push!(controls, ("7_z0_pushed_past_convergence_fails_j1", c7))

    c8 = deepcopy(cert)
    c8["verification_params"]["cutoff_J"] = BigInt(1000)
    push!(controls, ("8_truncated_J_1000_fails_j1_supersolution", c8))

    c9 = deepcopy(cert)
    c9["gamma_lb_num_dec"] = string(parse_exact_bigint(cert["gamma_ub_num_dec"], "gub") + 1)
    c9["gamma_ub_num_dec"] = string(parse_exact_bigint(cert["gamma_ub_num_dec"], "gub") + 2)
    c9["c55_lb_cutoff_num_dec"] = string(parse_exact_bigint(cert["c55_ub_num_dec"], "cub") + 1)
    c9["c55_ub_num_dec"] = string(parse_exact_bigint(cert["c55_ub_num_dec"], "cub") + 2)
    push!(controls, ("9_gamma_lb_pushed_above_cutoff_fails_obstruction", c9))

    c10 = deepcopy(cert)
    c10["lower_obstruction_witness"]["u_lo_num_dec"] = string(parse_exact_bigint(cert["lower_obstruction_witness"]["u_lo_num_dec"], "ulo") + BigInt(10)^5)
    c10["lower_obstruction_witness"]["u_hi_num_dec"] = string(parse_exact_bigint(cert["lower_obstruction_witness"]["u_hi_num_dec"], "uhi") + BigInt(10)^5)
    push!(controls, ("10_shifted_u_bracket_fails_h_prime_sign", c10))

    rejected = 0
    for (name, payload) in controls
        caught = false
        err_msg = ""
        try
            if payload == "RAW_FLOAT"
                parse_strict_json("{\"x\": 1.5}")
            else
                verify_certificate_dict(payload; verbose=false)
            end
        catch e
            caught = true
            err_msg = sprint(showerror, e)
        end
        if !caught
            error("NEGATIVE CONTROL FAILED TO REJECT: $name")
        end
        rejected += 1
        println("  [NEG-CTRL PASS] $name: rejected ($err_msg)")
    end
    println("ALL $rejected/$(length(controls)) ADVERSARIAL NEGATIVE CONTROLS REJECTED!")
end

function main()
    t0 = time_ns()
    if length(ARGS) < 1
        error("Usage: julia verify_c55a_engine2.jl <cert_c55a.json>")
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
