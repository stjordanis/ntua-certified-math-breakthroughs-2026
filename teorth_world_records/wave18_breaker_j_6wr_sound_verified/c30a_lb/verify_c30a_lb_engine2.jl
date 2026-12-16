#!/usr/bin/env julia
#=
Disjoint Engine 2 independent verifier for C_30a LB (C_30a >= 26817/2500 = 10.7268):
  - Written in Julia 1.12 using exact Rational{BigInt} + 512-bit MPFR BigFloat
    with hardware RoundDown / RoundUp directed rounding.
  - Independently verifies ALL 5 proof stages:
      [1/5] Pure-rational leaf-insertion & Harris inequalities
      [2/5] Exhaustive 512-bit MPFR outward IV evaluation of all 6,918 plane forests |L| <= 9
      [3/5] All 1,360 moment-LP duals (all j >= 0 to infinity) + exact rational DP m = 0..135
      [4/5] 1-line homogeneous geometric tail contraction (all m > 135 to infinity)
      [5/5] 12-exponential signed density contradiction (all m >= 0 to infinity)
  - Positive calibration ([Gu2026] Thm 1.2) + 4/4 hostile negative controls.
  - Zero @assert macros; portable paths via @__DIR__.
=#

using SHA

const MPFR_PREC = 512
setprecision(BigFloat, MPFR_PREC)

# Minimal strict zero-float JSON parser (handles dicts, arrays, strings, ints; rejects JSON floats!)
function parse_strict_json(src::String)
    pos = 1
    n = lastindex(src)
    function skip_ws()
        while pos <= n && (src[pos] == ' ' || src[pos] == '\n' || src[pos] == '\r' || src[pos] == '\t')
            pos = nextind(src, pos)
        end
    end
    function parse_val()
        skip_ws()
        pos > n && error("Unexpected EOF in JSON")
        ch = src[pos]
        if ch == '{'
            pos = nextind(src, pos)
            d = Dict{String, Any}()
            skip_ws()
            if pos <= n && src[pos] == '}'
                pos = nextind(src, pos)
                return d
            end
            while true
                k = parse_str()
                skip_ws()
                (pos <= n && src[pos] == ':') || error("Expected ':' in JSON object")
                pos = nextind(src, pos)
                d[k] = parse_val()
                skip_ws()
                if pos <= n && src[pos] == ','
                    pos = nextind(src, pos)
                elseif pos <= n && src[pos] == '}'
                    pos = nextind(src, pos)
                    return d
                else
                    error("Expected ',' or '}' in JSON object")
                end
            end
        elseif ch == '['
            pos = nextind(src, pos)
            arr = Any[]
            skip_ws()
            if pos <= n && src[pos] == ']'
                pos = nextind(src, pos)
                return arr
            end
            while true
                push!(arr, parse_val())
                skip_ws()
                if pos <= n && src[pos] == ','
                    pos = nextind(src, pos)
                elseif pos <= n && src[pos] == ']'
                    pos = nextind(src, pos)
                    return arr
                else
                    error("Expected ',' or ']' in JSON array")
                end
            end
        elseif ch == '"'
            return parse_str()
        elseif ch == '-' || ('0' <= ch <= '9')
            start = pos
            if src[pos] == '-'
                pos = nextind(src, pos)
            end
            while pos <= n && ('0' <= src[pos] <= '9')
                pos = nextind(src, pos)
            end
            if pos <= n && (src[pos] == '.' || src[pos] == 'e' || src[pos] == 'E')
                error("JSON float literal rejected by zero-float verifier near index $start")
            end
            return parse(Int, src[start:prevind(src, pos)])
        else
            error("Unexpected JSON token '$ch' at index $pos")
        end
    end
    function parse_str()
        skip_ws()
        (pos <= n && src[pos] == '"') || error("Expected '\"'")
        pos = nextind(src, pos)
        buf = IOBuffer()
        while pos <= n && src[pos] != '"'
            if src[pos] == '\\'
                pos = nextind(src, pos)
                pos <= n || error("Unterminated escape")
                write(buf, src[pos])
            else
                write(buf, src[pos])
            end
            pos = nextind(src, pos)
        end
        (pos <= n && src[pos] == '"') || error("Unterminated string")
        pos = nextind(src, pos)
        return String(take!(buf))
    end
    val = parse_val()
    skip_ws()
    pos <= n && error("Trailing characters in JSON")
    return val
end

function parse_rat(s::String)::Rational{BigInt}
    parts = split(s, '/')
    if length(parts) == 1
        return parse(BigInt, parts[1]) // BigInt(1)
    elseif length(parts) == 2
        d = parse(BigInt, parts[2])
        d > 0 || error("Non-positive rational denominator: $s")
        return parse(BigInt, parts[1]) // d
    else
        error("Malformed rational string: $s")
    end
end

struct IV
    lo::BigFloat
    hi::BigFloat
end

function iv_rat(q::Rational{BigInt})::IV
    lo = setrounding(BigFloat, RoundDown) do; BigFloat(numerator(q)) / BigFloat(denominator(q)); end
    hi = setrounding(BigFloat, RoundUp) do; BigFloat(numerator(q)) / BigFloat(denominator(q)); end
    lo <= hi || error("Interval inversion")
    return IV(lo, hi)
end

iv_int(k::Int) = IV(BigFloat(k), BigFloat(k))
iv_add(a::IV, b::IV) = IV(setrounding(BigFloat, RoundDown) do; a.lo + b.lo; end,
                          setrounding(BigFloat, RoundUp) do; a.hi + b.hi; end)
iv_sub(a::IV, b::IV) = IV(setrounding(BigFloat, RoundDown) do; a.lo - b.hi; end,
                          setrounding(BigFloat, RoundUp) do; a.hi - b.lo; end)

function iv_mul(a::IV, b::IV)::IV
    lo = setrounding(BigFloat, RoundDown) do
        min(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    end
    hi = setrounding(BigFloat, RoundUp) do
        max(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    end
    return IV(lo, hi)
end

function iv_mul_nn(a::IV, b::IV)::IV
    lo = setrounding(BigFloat, RoundDown) do; a.lo * b.lo; end
    hi = setrounding(BigFloat, RoundUp) do; a.hi * b.hi; end
    return IV(lo, hi)
end

function iv_div_pos(a::IV, b::IV)::IV
    b.lo > 0 || error("Division by non-positive interval")
    lo = setrounding(BigFloat, RoundDown) do
        a.lo >= 0 ? a.lo / b.hi : a.lo / b.lo
    end
    hi = setrounding(BigFloat, RoundUp) do
        a.hi >= 0 ? a.hi / b.lo : a.hi / b.hi
    end
    return IV(lo, hi)
end

function iv_sqrt(a::IV)::IV
    a.lo >= 0 || error("iv_sqrt on negative interval")
    lo = setrounding(BigFloat, RoundDown) do; sqrt(a.lo); end
    hi = setrounding(BigFloat, RoundUp) do; sqrt(a.hi); end
    return IV(lo, hi)
end

function iv_ln(a::IV)::IV
    a.lo > 0 || error("iv_ln on non-positive interval")
    lo = setrounding(BigFloat, RoundDown) do; log(a.lo); end
    hi = setrounding(BigFloat, RoundUp) do; log(a.hi); end
    return IV(lo, hi)
end

function iv_pow_nat(a::IV, e::Int)::IV
    (e >= 0 && a.lo >= 0) || error("iv_pow_nat requires e >= 0 and a >= 0")
    res = iv_int(1)
    base = a
    n = e
    while n > 0
        if (n & 1) == 1
            res = iv_mul_nn(res, base)
        end
        n >>= 1
        if n > 0
            base = iv_mul_nn(base, base)
        end
    end
    return res
end

function eval_density_iv(p_rat::Rational{BigInt})
    rho = BigInt(4) // BigInt(27)
    (0 < p_rat < 1 // 2) || error("p out of (0, 1/2)")
    h_p = 1 - rho * ((1 + p_rat)^2) // p_rat
    E_p = 1 - rho * ((1 + p_rat)^2)
    (h_p > 0 && E_p > 0) || error("Require h_rho(p) > 0 and E_p > 0")
    w_p = 1 + h_p // E_p
    lam_rat = h_p // (rho * w_p * w_p)
    (0 < lam_rat < 1) || error("lam out of (0, 1)")

    D_lam = (1 - p_rat * p_rat) * w_p // E_p
    u_star = lam_rat * rho
    rho * D_lam < 1 || error("rho * D_lam >= 1")
    s0 = (rho * D_lam) // (1 - rho * D_lam)
    (0 < s0 < 1 // 3) || error("Require 0 < s0* < 1/3")
    h_s0 = 1 - rho * ((1 + s0)^2) // s0
    b_s0 = rho * (1 + s0) // s0
    H_star = h_s0 // rho
    (0 < H_star < (BigInt(729)^2) // (BigInt(589)^2)) || error("H* root separation failed")

    B_quad = H_star + (BigInt(27) // BigInt(16)) * b_s0
    disc_P = B_quad * B_quad - 4 * H_star
    disc_P > 0 || error("disc_P <= 0")
    W_iv = iv_div_pos(iv_add(iv_rat(B_quad), iv_sqrt(iv_rat(disc_P))), iv_int(2))
    tV0_iv = iv_div_pos(iv_sub(W_iv, iv_int(1)), iv_rat(b_s0))

    c_star = (BigInt(1) // BigInt(3)) + (BigInt(4) // BigInt(9)) * u_star * D_lam
    disc_Q = c_star * c_star - (BigInt(4) // BigInt(3)) * u_star
    disc_Q > 0 || error("disc_Q <= 0")
    g_iv = iv_div_pos(iv_sub(iv_rat(c_star), iv_sqrt(iv_rat(disc_Q))), iv_int(2))
    denom_gdot = iv_sub(iv_rat(c_star), iv_mul(iv_int(2), g_iv))
    denom_tV = iv_sub(iv_rat(BigInt(1) // BigInt(3)), g_iv)
    (denom_gdot.lo > 0 && denom_tV.lo > 0) || error("Non-positive density denominator")

    coeff_g = iv_rat((BigInt(4) // BigInt(9)) - (BigInt(16) // BigInt(27)) * u_star * D_lam)
    gdot_iv = iv_div_pos(iv_sub(iv_rat((BigInt(4) // BigInt(9)) * u_star), iv_mul(coeff_g, g_iv)), denom_gdot)
    tV_iv = iv_div_pos(iv_sub(iv_rat(BigInt(1) // BigInt(2)), iv_mul(iv_rat(BigInt(4) // BigInt(9)), tV0_iv)), denom_tV)
    num_tVdot = iv_sub(
        iv_add(iv_int(1), iv_mul(iv_rat(BigInt(16) // BigInt(27)), tV0_iv)),
        iv_mul(iv_sub(iv_rat(BigInt(4) // BigInt(9)), gdot_iv), tV_iv)
    )
    tVdot_iv = iv_div_pos(num_tVdot, denom_tV)
    V_iv = iv_add(iv_rat(BigInt(1) // BigInt(2)), iv_mul(g_iv, tV_iv))
    Vdot_iv = iv_add(iv_int(1), iv_add(iv_mul(gdot_iv, tV_iv), iv_mul(g_iv, tVdot_iv)))
    dens_iv = iv_add(iv_mul(iv_rat(BigInt(5) // BigInt(9)), V_iv), iv_mul(iv_rat(BigInt(1) // BigInt(6)), Vdot_iv))
    return lam_rat, dens_iv
end

function verify_cert_jl(cert::Dict{String, Any}; verbose::Bool=true)
    ps = cert["parameters"]
    claimed_lb = parse_rat(cert["claimed_lb"])
    prior_lb = parse_rat(cert["prior_live_teorth_record"]["lb"])
    claimed_lb > prior_lb || error("claimed_lb does not beat prior_lb")

    z = parse_rat(ps["z"])
    z * claimed_lb == 1 || error("z * claimed_lb != 1")
    mu1 = parse_rat(ps["mu1"])
    q = parse_rat(ps["q"])
    t0 = parse_rat(ps["t0"])
    theta = parse_rat(ps["theta"])
    v = parse_rat(ps["v"])
    m_exact = Int(ps["m_exact"])
    M_cert = Int(ps["M_cert"])
    J_check = Int(ps["J_check"])
    M_tail_check = Int(ps["M_tail_check"])
    s_rats = [parse_rat(x) for x in ps["s_pts"]]
    idx_r = Int(ps["idx_r"]) + 1  # 1-indexed in Julia
    K = length(s_rats)

    # [1] Pure-rational leaf-insertion & Harris checks
    (0 < z <= 1 // 4) || error("z out of (0, 1/4]")
    (1 < mu1 <= 2 && z > (1 - 1 // mu1) // mu1) || error("mu1 leaf check failed")
    (t0 == q * (1 - q) && 0 < q < 1 // 2 && theta * z == t0) || error("t0/q/theta mismatch")
    (1 < theta <= 2 && z * mu1 <= 1 // 4 && z * mu1 > (1 - 1 // theta) // theta) || error("theta leaf check failed")
    inv_v2 = 1 // (v * v)
    (v > 0 && inv_v2 < 1 // 2 && z * theta * theta < inv_v2 * (1 - inv_v2)) || error("Harris check failed")

    r = 1 // (1 - q)
    q * v < 1 || error("q * v >= 1")
    Bv = 1 // (1 - q * v)
    Br = 1 // (1 - q * r)
    a = r // v
    c = (r - 1) // (1 - a)
    (1 <= idx_r <= K && s_rats[idx_r] == r && s_rats[K] > r) || error("s_pts / idx_r invalid")
    for i in 1:K
        (0 <= s_rats[i] < v) || error("s_pts[$i] out of [0, v)")
        i > 1 && (s_rats[i - 1] < s_rats[i] || error("s_pts not strictly increasing"))
    end
    u_rats = [s // v for s in s_rats]
    Bs_rats = [1 // (1 - q * s) for s in s_rats]
    beta_rats = [Bs_rats[k] // Bv for k in 1:K]
    verbose && println("  [1/5] Pure-rational leaf-insertion & Harris checks: PASS")

    B_cert = [[parse_rat(x) for x in row] for row in cert["B_cert"]]
    length(B_cert) == M_cert + 1 || error("B_cert row count mismatch")
    for k in 1:K
        B_cert[1][k] >= 1 || error("B_cert[0] < 1")
    end

    # [2] Exhaustive 512-bit MPFR outward IV over ALL 6,918 plane forests |L| <= 9
    r_iv = iv_rat(r)
    r_rm1_iv = iv_rat(r * (r - 1))
    Bv_iv = iv_rat(Bv)
    c_iv = iv_rat(c)
    Bs_iv = [iv_rat(x) for x in Bs_rats]
    d_rats = [(k == idx_r || s_rats[k] == 0) ? (BigInt(0) // BigInt(1)) : ((r - 1) * s_rats[k]) // (s_rats[k] - r) for k in 1:K]
    d_ivs = [iv_rat(x) for x in d_rats]
    B_jet_iv = [iv_rat((Br^(k + 1)) * (q^k)) for k in 0:m_exact]
    B_cert_lo = [[iv_rat(x).lo for x in row] for row in B_cert]

    function apply_R_jl(Fv::IV, vals_s::Vector{IV}, jet_r::Vector{IV}, out_len::Int)
        g = Vector{IV}(undef, out_len)
        g[1] = iv_add(jet_r[1], iv_mul_nn(r_rm1_iv, jet_r[2]))
        for k_i in 2:out_len
            g[k_i] = iv_add(iv_mul_nn(r_iv, jet_r[k_i]), iv_mul_nn(r_rm1_iv, jet_r[k_i + 1]))
        end
        res_jet = Vector{IV}(undef, out_len)
        for k_i in 1:out_len
            acc = iv_int(0)
            for j_i in 1:k_i
                acc = iv_add(acc, iv_mul_nn(B_jet_iv[j_i], g[k_i - j_i + 1]))
            end
            res_jet[k_i] = acc
        end
        res_v = iv_mul(Bv_iv, iv_add(Fv, iv_mul(c_iv, iv_sub(Fv, jet_r[1]))))
        res_v.lo > 0 || error("Non-positive W_L(v)")
        res_s = Vector{IV}(undef, K)
        for k in 1:K
            if k == idx_r
                res_s[k] = res_jet[1]
            elseif s_rats[k] == 0
                res_s[k] = iv_int(1)
            else
                vk = iv_mul(Bs_iv[k], iv_add(vals_s[k], iv_mul(d_ivs[k], iv_sub(vals_s[k], jet_r[1]))))
                vk.lo >= 0 || error("Negative W_L(s_$k)")
                res_s[k] = vk
            end
        end
        return res_v, res_s, res_jet
    end

    one_iv = iv_int(1); zero_iv = iv_int(0)
    init_jet = [one_iv; fill(zero_iv, m_exact)]
    forests = Dict{Int, Vector{Tuple{IV, Vector{IV}, Vector{IV}}}}(0 => [(one_iv, fill(one_iv, K), init_jet)])
    tot_f = 1
    for m in 1:m_exact
        D = m_exact - m + 1
        cur = Tuple{IV, Vector{IV}, Vector{IV}}[]
        for l in 0:(m - 1)
            c_sz = m - 1 - l
            RL_list = [apply_R_jl(Fv, vs, jt, D) for (Fv, vs, jt) in forests[l]]
            C_list = forests[c_sz]
            for (rv, rs, rj) in RL_list
                for (cv, cs, cj) in C_list
                    nv = iv_mul_nn(rv, cv)
                    ns = [iv_mul_nn(rs[k], cs[k]) for k in 1:K]
                    nj = Vector{IV}(undef, D)
                    for k_i in 1:D
                        acc = zero_iv
                        for j_i in 1:k_i
                            acc = iv_add(acc, iv_mul_nn(rj[j_i], cj[k_i - j_i + 1]))
                        end
                        nj[k_i] = acc
                    end
                    for k in 1:K
                        y_hi = setrounding(BigFloat, RoundUp) do; ns[k].hi / nv.lo; end
                        y_hi <= B_cert_lo[m + 1][k] || error("Exact forest bound FAILED at |L|=$m, k=$k")
                    end
                    push!(cur, (nv, ns, nj))
                end
            end
        end
        expected_cat = div(binomial(2 * m, m), m + 1)
        length(cur) == expected_cat || error("Catalan count mismatch at m=$m")
        forests[m] = cur
        tot_f += length(cur)
    end
    verbose && println("  [2/5] Exhaustive 512-bit MPFR forests |L|<=$m_exact ($tot_f forests): PASS")

    # [3] All 1,360 moment-LP duals (all j >= 0 to infinity) + exact rational DP
    u_ivs = [iv_rat(x) for x in u_rats]
    a_iv = iv_rat(a)
    beta_ivs = [iv_rat(x) for x in beta_rats]
    U_pow = [[j == 0 ? one_iv : iv_pow_nat(u_ivs[i], j) for i in 1:K] for j in 0:J_check]
    a_pow = [j == 0 ? one_iv : iv_pow_nat(a_iv, j) for j in 0:J_check]
    u_top = u_rats[K]
    a_over_utop = a // u_top
    (a_over_utop < 1 && BigInt(J_check) > a_over_utop // (1 - a_over_utop)) || error("Invalid J_check tail regime")

    G_iv = [[zero_iv for _ in 0:J_check] for _ in 1:K]
    for k in 1:K
        for j in 0:J_check
            if k == idx_r
                G_iv[k][j + 1] = iv_mul_nn(beta_ivs[k], iv_mul_nn(a_pow[j + 1], iv_rat(1 + j * (r - 1))))
            elseif s_rats[k] == 0
                G_iv[k][j + 1] = (j == 0) ? beta_ivs[k] : zero_iv
            else
                G_iv[k][j + 1] = iv_mul(beta_ivs[k], iv_add(U_pow[j + 1][k], iv_mul(d_ivs[k], iv_sub(U_pow[j + 1][k], a_pow[j + 1]))))
            end
        end
    end

    a_utop_J = iv_pow_nat(iv_rat(a_over_utop), J_check)
    uk_utop_J = [iv_pow_nat(iv_rat(u_rats[k] // u_top), J_check) for k in 1:K]

    function tail_rhs_ub(k::Int, mu_rat::Rational{BigInt})::BigFloat
        if k == idx_r
            return iv_mul_nn(iv_rat(beta_rats[k] + mu_rat * c + beta_rats[k] * (r - 1) * J_check), a_utop_J).hi
        elseif s_rats[k] == 0
            return iv_mul_nn(iv_rat(mu_rat * c), a_utop_J).hi
        else
            c_u = beta_rats[k] * (1 + d_rats[k])
            c_a = mu_rat * c - beta_rats[k] * d_rats[k]
            acc = BigFloat(0)
            if c_u > 0
                t_u = (k == K) ? iv_rat(c_u).hi : iv_mul_nn(iv_rat(c_u), uk_utop_J[k]).hi
                acc = setrounding(BigFloat, RoundUp) do; acc + t_u; end
            end
            if c_a > 0
                t_a = iv_mul_nn(iv_rat(c_a), a_utop_J).hi
                acc = setrounding(BigFloat, RoundUp) do; acc + t_a; end
            end
            return acc
        end
    end

    step_certs = cert["step_certs"]
    length(step_certs) == M_cert + 1 || error("step_certs length mismatch")
    mu_table = Vector{Vector{Rational{BigInt}}}(undef, M_cert + 1)
    for m in 0:M_cert
        row_mu = Vector{Rational{BigInt}}(undef, K)
        for k in 1:K
            entry = step_certs[m + 1][k]
            mu_rat = parse_rat(entry["mu"])
            lam_rats = [parse_rat(x) for x in entry["lam"]]
            (length(lam_rats) == K + 1 && all(>=(0), lam_rats) && 0 <= mu_rat <= 1) || error("Invalid step dual at m=$m, k=$k")
            obj_lhs = lam_rats[1] + sum(lam_rats[1 + i] * B_cert[m + 1][i] for i in 1:K)
            obj_lhs <= mu_rat * (1 + c) || error("Objective failed at m=$m, k=$k")
            lam_ivs = [iv_rat(lv) for lv in lam_rats]
            muc_iv = iv_rat(mu_rat * c)
            for j in 0:J_check
                lhs_lo = lam_ivs[1].lo
                for i in 1:K
                    lhs_lo = setrounding(BigFloat, RoundDown) do; lhs_lo + lam_ivs[1 + i].lo * U_pow[j + 1][i].lo; end
                end
                rhs_hi = setrounding(BigFloat, RoundUp) do; G_iv[k][j + 1].hi + muc_iv.hi * a_pow[j + 1].hi; end
                lhs_lo >= rhs_hi || error("Step j-ineq failed at m=$m, k=$k, j=$j")
            end
            lam_ivs[K + 1].lo >= tail_rhs_ub(k, mu_rat) || error("Step infinite-j tail failed at m=$m, k=$k")
            row_mu[k] = mu_rat
        end
        mu_table[m + 1] = row_mu
    end
    for m in (m_exact + 1):M_cert
        for l in 0:(m - 1)
            c_sz = m - 1 - l
            for k in 1:K
                mu_table[l + 1][k] * B_cert[c_sz + 1][k] <= B_cert[m + 1][k] || error("DP failed at m=$m, l=$l, k=$k")
            end
        end
    end
    verbose && println("  [3/5] All $((M_cert+1)*K) moment-LP duals (all j>=0 to inf) + exact rational DP: PASS")

    # [4] 1-line homogeneous geometric tail contraction
    tc = cert["tail_contraction"]
    rho_tail = parse_rat(tc["rho_tail"])
    (0 < rho_tail < 1) || error("rho_tail out of (0, 1)")
    w_rats = [parse_rat(x) for x in tc["w"]]
    (length(w_rats) == K && all(x -> 0 < x <= 1, w_rats)) || error("Invalid w vector")
    alpha_rats = [[parse_rat(x) for x in row] for row in tc["alpha"]]
    for k in 1:K
        all(>=(0), alpha_rats[k]) || error("Negative alpha")
        al_ivs = [iv_rat(x) for x in alpha_rats[k]]
        for j in 0:J_check
            lhs_lo = BigFloat(0)
            for i in 1:K
                lhs_lo = setrounding(BigFloat, RoundDown) do; lhs_lo + al_ivs[i].lo * U_pow[j + 1][i].lo; end
            end
            lhs_lo >= G_iv[k][j + 1].hi || error("Tail homogeneous j-ineq failed at k=$k, j=$j")
        end
        al_ivs[K].lo >= tail_rhs_ub(k, BigInt(0) // BigInt(1)) || error("Tail homogeneous inf-j failed at k=$k")
    end
    denom_tail = 1 + c * (1 - B_cert[M_cert + 1][idx_r])
    for k in 1:K
        tw_k = sum(alpha_rats[k][i] * w_rats[i] for i in 1:K) // denom_tail
        tw_k <= rho_tail * w_rats[k] || error("Tail spectral inequality failed at k=$k")
    end
    rt_iv = iv_rat(rho_tail)
    rt_pows = Vector{IV}(undef, 2 * M_cert + 3)
    rt_pows[1] = one_iv
    for e in 1:(2 * M_cert + 2)
        rt_pows[e + 1] = iv_mul_nn(rt_pows[e], rt_iv)
    end
    w_ivs = [iv_rat(wk) for wk in w_rats]
    for m in 0:M_cert
        for k in 1:K
            iv_rat(B_cert[m + 1][k]).hi <= rt_pows[m + 1].lo || error("Tail base B failed at m=$m, k=$k")
            iv_rat(mu_table[m + 1][k]).hi <= rt_pows[m + 2].lo || error("Tail base mu failed at m=$m, k=$k")
        end
    end
    for k in 1:K
        iv_rat(B_cert[M_cert + 1][k]).hi <= iv_mul_nn(w_ivs[k], rt_pows[M_cert + 1]).lo || error("Tail anchor failed")
    end
    for l in 0:M_cert
        for c_i in (M_cert - l):M_cert
            tot = l + 1 + c_i
            for k in 1:K
                p_hi = iv_mul_nn(iv_rat(mu_table[l + 1][k]), iv_rat(B_cert[c_i + 1][k])).hi
                p_hi <= iv_mul_nn(w_ivs[k], rt_pows[tot + 1]).lo || error("Tail bridge failed at l=$l, c=$c_i, k=$k")
            end
        end
    end
    verbose && println("  [4/5] 1-line homogeneous geometric tail contraction (all m>$M_cert to inf): PASS")

    # [5] 12-exponential signed density contradiction
    seb = cert["signed_exponential_bound"]
    gamma0 = parse_rat(seb["gamma0"])
    p_rats = [parse_rat(x) for x in seb["p"]]
    c_rats = [parse_rat(x) for x in seb["c"]]
    nP = length(p_rats)
    lam_rats = Rational{BigInt}[]
    d_ex_ivs = IV[]
    for i in 1:nP
        li, di_iv = eval_density_iv(p_rats[i])
        i > 1 && (lam_rats[end] < li || error("lambda_i not strictly increasing"))
        push!(lam_rats, li); push!(d_ex_ivs, di_iv)
    end
    (lam_rats[nP] > rho_tail && c_rats[nP] > 0) || error("Top lambda <= rho_tail or c[-1] <= 0")

    gamma0_iv = iv_rat(gamma0)
    gamma0_iv.hi <= iv_ln(iv_rat(1 + c)).lo || error("gamma0 > ln(1 + c)")
    lam_ivs = [iv_rat(li) for li in lam_rats]
    c_exp_ivs = [iv_rat(ci) for ci in c_rats]
    lam_cur = fill(one_iv, nP)
    rt_cur = one_iv
    for m in 0:(M_tail_check - 1)
        bm_iv = (m <= M_cert) ? IV(BigFloat(0), iv_rat(B_cert[m + 1][idx_r]).hi) : iv_mul_nn(w_ivs[idx_r], rt_cur)
        arg_lo = iv_sub(iv_rat(1 + c), iv_mul_nn(c_iv, bm_iv)).lo
        arg_lo > 0 || error("Non-positive log arg at m=$m")
        rhs_lo = iv_ln(IV(arg_lo, arg_lo)).lo
        s_iv = zero_iv
        for i in 1:nP
            s_iv = iv_add(s_iv, iv_mul(c_exp_ivs[i], lam_cur[i]))
        end
        iv_sub(gamma0_iv, s_iv).hi <= rhs_lo || error("Signed exponential bound failed at m=$m")
        for i in 1:nP
            lam_cur[i] = iv_mul_nn(lam_cur[i], lam_ivs[i])
        end
        rt_cur = iv_mul_nn(rt_cur, rt_iv)
    end

    # Single-point infinite-m domination at M_tail_check
    x_max_iv = iv_mul_nn(w_ivs[idx_r], rt_cur)
    C_lin_iv = iv_div_pos(c_iv, iv_sub(iv_rat(1 + c), iv_mul_nn(c_iv, x_max_iv)))
    lam_top = lam_rats[nP]
    dom_iv = iv_rat(c_rats[nP])
    for i in 1:(nP - 1)
        if c_rats[i] < 0
            dom_iv = iv_sub(dom_iv, iv_mul_nn(iv_rat(-c_rats[i]), iv_pow_nat(iv_rat(lam_rats[i] // lam_top), M_tail_check)))
        end
    end
    dom_iv = iv_sub(dom_iv, iv_mul_nn(C_lin_iv, iv_mul_nn(w_ivs[idx_r], iv_pow_nat(iv_rat(rho_tail // lam_top), M_tail_check))))
    dom_iv.lo > 0 || error("Infinite-m tail domination failed")

    log_zBv_rho = iv_ln(iv_rat((z * Bv) // (BigInt(4) // BigInt(27))))
    exp_cost = zero_iv
    for i in 1:nP
        exp_cost = iv_add(exp_cost, iv_mul(c_exp_ivs[i], d_ex_ivs[i]))
    end
    margin_iv = iv_sub(iv_add(log_zBv_rho, gamma0_iv), exp_cost)
    margin_iv.lo > 0 || error("Final contradiction margin <= 0")
    if verbose
        println("  [5/5] 12-exponential signed density contradiction (all m>=0 to inf): PASS")
        println("        Tail domination @ m=$M_tail_check: [$(string(dom_iv.lo)[1:14]), $(string(dom_iv.hi)[1:14])] > 0")
        println("        FINAL CONTRADICTION MARGIN:        [$(string(margin_iv.lo)[1:14]), $(string(margin_iv.hi)[1:14])] > 0")
    end
    return margin_iv
end

function main()
    t0 = time_ns()
    cert_path = joinpath(@__DIR__, "c30a_lb_cert.json")
    raw = read(cert_path)
    nbytes = length(raw)
    digest = bytes2hex(sha256(raw))
    cert = parse_strict_json(String(copy(raw)))

    println("========================================================================")
    println("C_30a LB DISJOINT ENGINE 2 VERIFIER (Julia Rational{BigInt} + 512b MPFR)")
    println("========================================================================")
    println("Certificate: c30a_lb_cert.json ($nbytes bytes)")
    println("SHA-256:     $digest")

    println("\n[1/3] Verifying primary WR certificate (C_30a >= 26817/2500 = 10.7268)...")
    verify_cert_jl(cert; verbose=true)

    println("\n[2/3] Positive calibration ([Gu2026] Thm 1.2, p=309/1000)...")
    _, d_gu = eval_density_iv(BigInt(309) // BigInt(1000))
    (d_gu.lo > iv_rat(BigInt(65613) // BigInt(100000)).hi && d_gu.hi < iv_rat(BigInt(33) // BigInt(50)).lo) || error("Gu calibration failed")
    println("  Calib [Gu2026]: d(lam) in [$(string(d_gu.lo)[1:12]), $(string(d_gu.hi)[1:12])] < 33/50  [PASS]")

    println("\n[3/3] Hostile negative controls (4/4 must fail)...")
    controls = [
        ("Lowered gamma0 violates final contradiction", c -> (c["signed_exponential_bound"]["gamma0"] = "1/5")),
        ("Violated Harris bound (v=269/100)", c -> (c["parameters"]["v"] = "269/100")),
        ("Tampered B_cert[5][r] below exact forest max", c -> (c["B_cert"][6][Int(c["parameters"]["idx_r"]) + 1] = "1/10")),
        ("Tampered rho_tail=9/10 violates spectral contraction", c -> (c["tail_contraction"]["rho_tail"] = "9/10")),
    ]
    for (idx, (lbl, mut)) in enumerate(controls)
        bad = deepcopy(cert)
        mut(bad)
        threw = false
        try
            verify_cert_jl(bad; verbose=false)
        catch e
            threw = true
            println("  Control $idx/4 ($lbl): REJECTED ($(first(sprint(showerror, e), 65)))  [PASS]")
        end
        threw || error("Negative control $idx ($lbl) was NOT rejected")
    end

    dt_ms = (time_ns() - t0) / 1.0e6
    println("\nENGINE 2 VERDICT: PASS ($(round(dt_ms, digits=1)) ms, 0 @assert, 512-bit MPFR directed rounding)")
end

main()
