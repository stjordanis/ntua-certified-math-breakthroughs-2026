#!/usr/bin/env julia
# Independent Engine 2 Pure-Stdlib Julia Verifier for C_17a Diagonal Ramsey Upper Bound.
# - Pure Julia stdlib ONLY (zero external packages, zero JSON3/JuMP/etc.).
# - Strict explicit ValidationError checks (no assertion macros, no IEEE binary floating-point types or literals).
# - Exact Rational{BigInt} arithmetic for every recursion and anti-cycle check,
#   plus MPFR BigFloat (precision 512 bits) with explicit RoundDown/RoundUp directed
#   rounding for transcendental log soundness and exp(c_star) < target_base certification.
# - Built-in Gu (2026) calibration and 5 forged negative controls (all strictly rejected).

const SCALE_15 = BigInt(10)^15
const BF_PREC = 512

struct VerificationError <: Exception
    msg::String
end

function require(cond::Bool, msg::String)
    cond || throw(VerificationError(msg))
    return nothing
end

# ---------------------------------------------------------------------------
# Minimal Zero-Float Strict JSON Parser (pure stdlib, rejects all JSON floats)
# ---------------------------------------------------------------------------
function skip_ws(s::String, i::Int)::Int
    n = ncodeunits(s)
    while i <= n
        c = codeunit(s, i)
        if c == 0x20 || c == 0x09 || c == 0x0a || c == 0x0d
            i += 1
        else
            break
        end
    end
    return i
end

function parse_json_str(s::String, i::Int)
    require(codeunit(s, i) == 0x22, "Expected '\"'")
    i += 1
    buf = IOBuffer()
    n = ncodeunits(s)
    while i <= n
        c = codeunit(s, i)
        if c == 0x22
            return String(take!(buf)), i + 1
        elseif c == 0x5c
            i += 1
            require(i <= n, "Unterminated escape")
            e = codeunit(s, i)
            if e == 0x22; write(buf, '"')
            elseif e == 0x5c; write(buf, '\\')
            elseif e == 0x2f; write(buf, '/')
            elseif e == 0x6e; write(buf, '\n')
            elseif e == 0x74; write(buf, '\t')
            elseif e == 0x72; write(buf, '\r')
            else; throw(VerificationError("Unsupported JSON escape"))
            end
            i += 1
        else
            write(buf, c)
            i += 1
        end
    end
    throw(VerificationError("Unterminated string"))
end

function parse_json_val(s::String, i::Int)
    i = skip_ws(s, i)
    n = ncodeunits(s)
    require(i <= n, "Unexpected EOF in JSON")
    c = codeunit(s, i)
    if c == 0x7b # '{'
        d = Dict{String, Any}()
        i = skip_ws(s, i + 1)
        if i <= n && codeunit(s, i) == 0x7d
            return d, i + 1
        end
        while true
            i = skip_ws(s, i)
            k, i = parse_json_str(s, i)
            i = skip_ws(s, i)
            require(i <= n && codeunit(s, i) == 0x3a, "Expected ':'")
            v, i = parse_json_val(s, i + 1)
            require(!haskey(d, k), "Duplicate JSON key: " * k)
            d[k] = v
            i = skip_ws(s, i)
            require(i <= n, "Unterminated object")
            ch = codeunit(s, i)
            if ch == 0x7d
                return d, i + 1
            elseif ch == 0x2c
                i += 1
            else
                throw(VerificationError("Expected ',' or '}'"))
            end
        end
    elseif c == 0x5b # '['
        arr = Any[]
        i = skip_ws(s, i + 1)
        if i <= n && codeunit(s, i) == 0x5d
            return arr, i + 1
        end
        while true
            v, i = parse_json_val(s, i)
            push!(arr, v)
            i = skip_ws(s, i)
            require(i <= n, "Unterminated array")
            ch = codeunit(s, i)
            if ch == 0x5d
                return arr, i + 1
            elseif ch == 0x2c
                i += 1
            else
                throw(VerificationError("Expected ',' or ']'"))
            end
        end
    elseif c == 0x22
        return parse_json_str(s, i)
    elseif c == 0x74 && i + 3 <= n && SubString(s, i, i + 3) == "true"
        return true, i + 4
    elseif c == 0x66 && i + 4 <= n && SubString(s, i, i + 4) == "false"
        return false, i + 5
    elseif c == 0x6e && i + 3 <= n && SubString(s, i, i + 3) == "null"
        return nothing, i + 4
    elseif c == 0x2d || (0x30 <= c <= 0x39)
        j = i
        if codeunit(s, j) == 0x2d
            j += 1
        end
        while j <= n && (0x30 <= codeunit(s, j) <= 0x39)
            j += 1
        end
        if j <= n && (codeunit(s, j) == 0x2e || codeunit(s, j) == 0x65 || codeunit(s, j) == 0x45)
            throw(VerificationError("JSON floating-point number strictly forbidden"))
        end
        return parse(BigInt, SubString(s, i, j - 1)), j
    else
        throw(VerificationError("Unexpected JSON token"))
    end
end

function parse_json_strict(s::String)
    val, i = parse_json_val(s, 1)
    i = skip_ws(s, i)
    require(i > ncodeunits(s), "Trailing tokens in JSON")
    return val
end

function parse_rat(val, label::String)::Rational{BigInt}
    require(val isa String, label * ": expected string")
    require(!occursin(".", val) && !occursin("e", val) && !occursin("E", val) && !occursin(" ", val), label * ": bad rat " * val)
    parts = split(val, "/")
    if length(parts) == 1
        return parse(BigInt, parts[1]) // BigInt(1)
    elseif length(parts) == 2
        den = parse(BigInt, parts[2])
        require(den > 0, label * ": nonpositive den")
        return parse(BigInt, parts[1]) // den
    else
        throw(VerificationError(label * ": malformed fraction " * val))
    end
end

function parse_bigint(val, label::String)::BigInt
    require(val isa BigInt, label * ": expected integer")
    return val
end

# ---------------------------------------------------------------------------
# Exact Rational Floor/Ceil at 10^-15 and Lemma 3.6 Upper Log L(t)
# ---------------------------------------------------------------------------
@inline function floor_star(x::Rational{BigInt})::Rational{BigInt}
    return fld(numerator(x) * SCALE_15, denominator(x)) // SCALE_15
end

@inline function ceil_star(x::Rational{BigInt})::Rational{BigInt}
    return cld(numerator(x) * SCALE_15, denominator(x)) // SCALE_15
end

function make_L(tail_bias::Rational{BigInt} = BigInt(0) // BigInt(1))
    cache = Dict{Rational{BigInt}, Rational{BigInt}}()
    S = SCALE_15
    S2 = S * S

    function L_base(t::Rational{BigInt})::Rational{BigInt}
        require((BigInt(1) // BigInt(4)) <= t <= (BigInt(4) // BigInt(1)), "L_base range")
        num = numerator(t)
        den = denominator(t)
        u_int = cld((num - den) * S, num + den)
        u2_int = u_int * u_int
        v_int = u_int
        acc_int = BigInt(1)
        for j in 1:2:79
            acc_int += cld(BigInt(2) * v_int, BigInt(j))
            if j < 79
                v_int = cld(u2_int * v_int, S2)
            end
        end
        return (acc_int // S) + tail_bias
    end

    L_half = L_base(BigInt(1) // BigInt(2))
    L_two = L_base(BigInt(2) // BigInt(1))
    cache[BigInt(1) // BigInt(2)] = L_half
    cache[BigInt(2) // BigInt(1)] = L_two

    function L(t::Rational{BigInt})::Rational{BigInt}
        hit = get(cache, t, nothing)
        if hit !== nothing
            return hit
        end
        require(t > 0, "L(t) requires t > 0")
        orig = t
        extra = BigInt(0) // BigInt(1)
        q4 = BigInt(1) // BigInt(4)
        four = BigInt(4) // BigInt(1)
        while t < q4
            t *= BigInt(2)
            extra += L_half
        end
        while t > four
            t //= BigInt(2)
            extra += L_two
        end
        val = L_base(t) + extra
        cache[orig] = val
        return val
    end

    return L, cache
end

function D_rat(L, p::Rational{BigInt}, r::Rational{BigInt})::Rational{BigInt}
    one_r = BigInt(1) // BigInt(1)
    a = p + (one_r - p) * r
    return a * L(a // p) + (one_r - p) * (one_r - r) * L(one_r - r)
end

function ub_start(L, a::Rational{BigInt}, b::Rational{BigInt}, p::Rational{BigInt}, s::Rational{BigInt})
    one_r = BigInt(1) // BigInt(1)
    require(0 < p < 1 && 0 < s < 1 && a > 0 && b > 0, "ub_start domain")
    L_inv_p = L(one_r // p)
    Lam = L(one_r // (one_r - s))
    Ts = (one_r - s) * (a - L_inv_p) // (one_r - p)
    u = one_r
    for _ in 1:5
        Z = L(one_r + u // p)
        V = s + Lam * u
        den = Lam * Z + V // (p + u)
        require(den > 0, "ub_start Newton den <= 0")
        u = floor_star(u - (Z * V - Ts) // den)
    end
    require(u > 0, "ub_start u <= 0")
    r = floor_star(u // (one_r + u))
    require(0 < r < 1, "ub_start r out of (0,1)")
    w = floor_star((a - L_inv_p) // (Lam + s * (one_r - r) // r))
    C = ceil_star(D_rat(L, p, r) + w * (L(one_r // s) - (one_r - s) * (one_r - r)))
    require(w > 0 && C > 0, "ub_start w,C > 0")
    z = w * (one_r - s) * (one_r - r) // r
    require(L_inv_p + w * Lam + (s // (one_r - s)) * z <= a, "ub_start Eq 3.6a")
    require(D_rat(L, p, r) + w * L(one_r // s) - r * z <= C, "ub_start Eq 3.6b")
    return w, a, b, C, r
end

function ub_step(L, w::Rational{BigInt}, A::Rational{BigInt}, b::Rational{BigInt}, C::Rational{BigInt},
                 p::Rational{BigInt}, x::Rational{BigInt}, alpha::Rational{BigInt}, theta::Rational{BigInt},
                 delta_tamper::Rational{BigInt} = BigInt(0) // BigInt(1))
    one_r = BigInt(1) // BigInt(1)
    require(0 < p < 1 && 0 < x < 1 && w > 0 && alpha >= 0 && theta >= 0, "ub_step domain")
    L_inv_p = L(one_r // p)
    h = (one_r - x) // x
    L1 = L(one_r // (one_r - x))
    L2 = L(one_r // x)
    z = h * (A - L_inv_p - w * L1)
    u = z // (one_r - p)
    if u <= 0
        r = BigInt(0) // BigInt(1)
    else
        u2 = u * u
        u3 = u2 * u
        u4 = u2 * u2
        v = p * (BigInt(1680) * u + BigInt(40) * u3)
        q_poly = BigInt(1680) - BigInt(840) * u + BigInt(180) * u2 - BigInt(20) * u3 + u4
        require(v + q_poly > 0, "ub_step Pade den <= 0")
        r = floor_star(v // (v + q_poly))
    end
    require(0 <= r < 1, "ub_step r out of [0,1)")
    D_pr = D_rat(L, p, r)
    den = L2 - theta - r * h * (alpha - L1)
    require(den > 0, "ub_step den <= 0")
    delta = floor_star((C - D_pr - w * L2 + r * z) // den) + delta_tamper
    require(delta > 0, "ub_step delta <= 0")
    w_new = w + delta
    A_new = A + delta * alpha
    C_new = C + delta * theta
    z_new = h * (A_new - L_inv_p - w_new * L1)
    require(C_new >= D_pr + w_new * L2 - r * z_new, "ub_step Eq 3.11a")
    require(r * z_new <= w_new * (one_r - x) * (one_r - r), "ub_step Eq 3.11b")
    A_up = ceil_star(A_new)
    C_up = ceil_star(C_new)
    require(L_inv_p + w_new * L1 + (x // (one_r - x)) * z_new <= A_up, "ub_step Eq 3.6a")
    require(D_pr + w_new * L2 - r * z_new <= C_up, "ub_step Eq 3.6b")
    return w_new, A_up, C_up, delta
end

function run_H(L, a::Rational{BigInt}, b::Rational{BigInt}, s::Rational{BigInt}, x_bar::Rational{BigInt}, n::Int)
    one_r = BigInt(1) // BigInt(1)
    alphas = Rational{BigInt}[]
    thetas = Rational{BigInt}[]
    ps = Rational{BigInt}[]
    mu_max = BigInt(0) // BigInt(1)
    for i in 1:n
        xi = s + (x_bar - s) * (BigInt(i) // BigInt(n))
        pi = one_r - xi
        w0, A, _, C, _ = ub_start(L, a, b, pi, s)
        w = w0
        for j in 1:(i - 1)
            require(ps[j] > pi, "run_H density order")
            w, A, C, _ = ub_step(L, w, A, b, C, pi, one_r - ps[j], alphas[j], thetas[j])
        end
        ai = ceil_star(A // (one_r + w))
        ti = ceil_star((b + C) // (one_r + w))
        mui = one_r - w0 // (one_r + w)
        require(0 < mui < 1 && ai > 0 && ti > 0, "run_H output")
        push!(alphas, ai); push!(thetas, ti); push!(ps, pi)
        if mui > mu_max
            mu_max = mui
        end
    end
    return alphas[end], thetas[end], mu_max
end

# ---------------------------------------------------------------------------
# MPFR Directed-Rounding BigFloat Audit (zero IEEE binary floating-point)
# ---------------------------------------------------------------------------
@inline function rat_to_bf_up_cur(q::Rational{BigInt})::BigFloat
    n = numerator(q); d = denominator(q)
    require(d > 0, "rat_to_bf_up nonpositive den")
    n_hi = setrounding(BigFloat, RoundUp) do; BigFloat(n); end
    d_adj = n >= 0 ? (setrounding(BigFloat, RoundDown) do; BigFloat(d); end) : (setrounding(BigFloat, RoundUp) do; BigFloat(d); end)
    require(d_adj > BigFloat(0), "rat_to_bf_up zero den")
    return setrounding(BigFloat, RoundUp) do; n_hi / d_adj; end
end

@inline function rat_to_bf_down_cur(q::Rational{BigInt})::BigFloat
    n = numerator(q); d = denominator(q)
    require(d > 0, "rat_to_bf_down nonpositive den")
    n_lo = setrounding(BigFloat, RoundDown) do; BigFloat(n); end
    d_adj = n >= 0 ? (setrounding(BigFloat, RoundUp) do; BigFloat(d); end) : (setrounding(BigFloat, RoundDown) do; BigFloat(d); end)
    require(d_adj > BigFloat(0), "rat_to_bf_down zero den")
    return setrounding(BigFloat, RoundDown) do; n_lo / d_adj; end
end

function rat_to_bf_up(q::Rational{BigInt})::BigFloat
    setprecision(BigFloat, BF_PREC) do; rat_to_bf_up_cur(q); end
end

function rat_to_bf_down(q::Rational{BigInt})::BigFloat
    setprecision(BigFloat, BF_PREC) do; rat_to_bf_down_cur(q); end
end

function fmt_bf_dec(x::BigFloat, digits::Int, is_ceil::Bool)::String
    setprecision(BigFloat, BF_PREC) do
        sc = BigInt(10)^digits
        sc_bf = BigFloat(sc)
        scaled = if is_ceil
            BigInt(ceil(setrounding(BigFloat, RoundUp) do; x * sc_bf; end))
        else
            BigInt(floor(setrounding(BigFloat, RoundDown) do; x * sc_bf; end))
        end
        ip = fld(scaled, sc)
        fp = mod(scaled, sc)
        return string(ip) * "." * lpad(string(fp), digits, '0')
    end
end

function mpfr_audit_L_and_exp(cache::Dict{Rational{BigInt}, Rational{BigInt}}, c_star::Rational{BigInt}, target_base::Rational{BigInt})
    # Algebraic Lemma 3.6 tail check
    require((BigInt(2) // BigInt(1)) * (BigInt(3) // BigInt(5))^81 * SCALE_15 < (BigInt(81) // BigInt(1)) * (BigInt(16) // BigInt(25)), "Tail check")
    setprecision(BigFloat, BF_PREC) do
        for (t, L_val) in cache
            t_hi = rat_to_bf_up_cur(t)
            ln_hi = setrounding(BigFloat, RoundUp) do; log(t_hi); end
            L_lo = rat_to_bf_down_cur(L_val)
            require(L_lo >= ln_hi, "MPFR caught L(t) < ln(t)")
        end
        c_hi = rat_to_bf_up_cur(c_star)
        exp_hi = setrounding(BigFloat, RoundUp) do; exp(c_hi); end
        c_lo = rat_to_bf_down_cur(c_star)
        exp_lo = setrounding(BigFloat, RoundDown) do; exp(c_lo); end
        tgt_lo = rat_to_bf_down_cur(target_base)
        require(exp_hi < tgt_lo, "MPFR rejected target_base <= exp(c_star)")
        return exp_lo, exp_hi
    end
end

function verify_cert(cert::Dict{String, Any}, run_full_diag::Bool = true)
    require(cert["schema"] == "c17a_diagonal_ramsey_ub_exact_v1", "Bad schema")
    require(cert["constant"] == "C_17a", "Bad constant")
    require(parse_bigint(cert["scale_15"], "scale_15") == SCALE_15, "Bad scale_15")
    target_base = parse_rat(cert["target_base"], "target_base")
    expected_c_star = parse_rat(cert["exact_exponent_c_star"], "exact_exponent_c_star")

    od = cert["offdiag_anticycle"]
    ds = cert["diagonal_schedule"]
    L, cache = make_L()

    a_I = parse_rat(od["a_I"], "a_I")
    b_I = parse_rat(od["b_I"], "b_I")
    a_O = parse_rat(od["a_O"], "a_O")
    b_O = parse_rat(od["b_O"], "b_O")
    require(a_I > b_I > 0 && a_O > b_O > 0, "Invalid I*, O* order")

    IO_s = parse_rat(od["IO_s"], "IO_s")
    IO_xb = parse_rat(od["IO_x_bar"], "IO_x_bar")
    IO_n = Int(parse_bigint(od["IO_n"], "IO_n"))
    al_IO, th_IO, mu_IO = run_H(L, a_I, b_I, IO_s, IO_xb, IO_n)
    L_inv_xb = L((BigInt(1) // BigInt(1)) // IO_xb)
    require(al_IO == parse_rat(od["IO_alpha_expected"], "IO_alpha"), "IO_alpha mismatch")
    require(th_IO == parse_rat(od["IO_theta_expected"], "IO_theta"), "IO_theta mismatch")
    require(L_inv_xb == parse_rat(od["IO_L_inv_xbar_expected"], "IO_L_inv_xb"), "IO_L_inv_xb mismatch")
    require(al_IO <= b_O && th_IO <= a_O && L_inv_xb <= a_O && 0 < mu_IO < 1, "From I* to O* failed")

    zeta_cut = parse_rat(od["OI_zeta_cut"], "OI_zeta_cut")
    c0 = (a_O + b_O) - (a_I + b_I)
    c1 = (a_O - b_O) - (a_I - b_I)
    require(0 < zeta_cut < 1 && c1 > 0 && c0 - c1 * zeta_cut < 0, "OI zeta_cut failed")

    M_sym = Int(parse_bigint(od["OI_sym_M"], "OI_sym_M"))
    step_sym = parse_rat(od["OI_sym_step"], "OI_sym_step")
    s_b_sym = parse_rat(od["OI_sym_s_base"], "OI_sym_s_base")
    s_m_sym = parse_rat(od["OI_sym_s_slope"], "OI_sym_s_slope")
    one_r = BigInt(1) // BigInt(1)
    half_r = BigInt(1) // BigInt(2)
    ps_s = [half_r + BigInt(M_sym - k) * step_sym for k in 0:(2 * M_sym)]
    al_s = Rational{BigInt}[]
    th_s = Rational{BigInt}[]
    mu_OI = BigInt(0) // BigInt(1)
    gap_sym = BigInt(1) // BigInt(1000)
    for i in 1:length(ps_s)
        pi = ps_s[i]
        si = s_b_sym + s_m_sym * (pi - half_r)
        w0, A, _, C, _ = ub_start(L, a_O, b_O, pi, si)
        w = w0
        for j in 1:(i - 1)
            xj = one_r - ps_s[j]
            if xj >= si + gap_sym
                w, A, C, _ = ub_step(L, w, A, b_O, C, pi, xj, al_s[j], th_s[j])
            end
        end
        ai = ceil_star(A // (one_r + w))
        ti = ceil_star((b_O + C) // (one_r + w))
        mui = one_r - w0 // (one_r + w)
        require(0 < mui < 1 && ai > 0 && ti > 0, "Sym row output")
        push!(al_s, ai); push!(th_s, ti)
        if mui > mu_OI; mu_OI = mui; end
    end
    require(mu_OI == parse_rat(od["OI_mu_max"], "OI_mu_max") && 0 < mu_OI < 1, "OI_mu_max")

    raw_ivs = od["OI_intervals"]
    require(raw_ivs isa Vector && length(raw_ivs) >= 1, "OI_intervals empty")
    cur_y = BigInt(0) // BigInt(1)
    for item in raw_ivs
        y0 = parse_rat(item[1], "y0")
        y1 = parse_rat(item[2], "y1")
        rk = Int(parse_bigint(item[3], "rk")) # 0-based index from JSON
        require(y0 == cur_y && y1 > y0 && M_sym <= rk <= 2 * M_sym, "Interval bounds/contiguity")
        rk_sym = 2 * M_sym - rk
        require(ps_s[rk + 1] + ps_s[rk_sym + 1] == one_r, "Sym density sum")
        A1, B1 = al_s[rk + 1], th_s[rk + 1]
        A2, B2 = al_s[rk_sym + 1], th_s[rk_sym + 1]
        for y_e in (y0, y1)
            rhs = a_I * (one_r - y_e) + b_I * (one_r + y_e)
            require(A1 * (one_r - y_e) + B1 * (one_r + y_e) <= rhs, "Red branch dom")
            require(A2 * (one_r + y_e) + B2 * (one_r - y_e) <= rhs, "Blue branch dom")
        end
        cur_y = y1
    end
    require(cur_y == zeta_cut, "OI_intervals incomplete")
    if !run_full_diag
        return nothing
    end

    # Diagonal recursion
    grid_den = parse_bigint(ds["grid_den"], "grid_den")
    i_start = Int(parse_bigint(ds["i_start"], "i_start"))
    i_end = Int(parse_bigint(ds["i_end"], "i_end"))
    require(BigInt(2) * BigInt(i_end) == grid_den, "Must terminate at p=1/2")
    s_c0 = parse_rat(ds["s_c0"], "s_c0")
    s_c1 = parse_rat(ds["s_c1"], "s_c1")
    s_c2 = parse_rat(ds["s_c2"], "s_c2")
    s_gap = parse_rat(ds["s_gap"], "s_gap")

    alphas_d = Dict{Int, Rational{BigInt}}()
    thetas_d = Dict{Int, Rational{BigInt}}()
    ps_d = Dict{Int, Rational{BigInt}}()
    steps = 0
    local final_w, final_A, final_C, a_end, t_end
    for i in i_start:i_end
        pi = one_r - (BigInt(i) // grid_den)
        dp = pi - half_r
        si = s_c0 + s_c1 * dp + s_c2 * dp * dp
        w0, A, _, C, _ = ub_start(L, a_O, b_O, pi, si)
        w = w0
        for j in i_start:(i - 1)
            xj = BigInt(j) // grid_den
            if xj >= si + s_gap
                w, A, C, _ = ub_step(L, w, A, b_O, C, pi, xj, alphas_d[j], thetas_d[j])
                steps += 1
            end
        end
        ai = ceil_star(A // (one_r + w))
        ti = ceil_star((b_O + C) // (one_r + w))
        mui = one_r - w0 // (one_r + w)
        require(0 < mui < 1 && ai > 0 && ti > 0, "Diag row")
        alphas_d[i] = ai; thetas_d[i] = ti; ps_d[i] = pi
        if i == i_end
            final_w = w; final_A = A; final_C = C; a_end = ai; t_end = ti
        end
    end
    c_star = a_end + t_end
    require(BigInt(steps) == parse_bigint(ds["expected_weight_steps"], "steps"), "steps mismatch")
    require(final_w == parse_rat(ds["expected_final_w"], "final_w"), "final_w mismatch")
    require(final_A == parse_rat(ds["expected_final_A"], "final_A"), "final_A mismatch")
    require(final_C == parse_rat(ds["expected_final_C"], "final_C"), "final_C mismatch")
    require(c_star == expected_c_star, "c_star mismatch")
    require(c_star < -L(one_r // target_base), "Rational log target bound failed")

    exp_lo, exp_hi = mpfr_audit_L_and_exp(cache, c_star, target_base)
    return (c_star = c_star, target_base = target_base, steps = steps, cached_L = length(cache), exp_lo = exp_lo, exp_hi = exp_hi)
end

function run_main()
    t0 = time_ns()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c17a_ub_cert.json")
    raw = read(cert_path, String)
    cert = parse_json_strict(raw)

    # Calibration: Gu (2026) From I_0 to O_0
    L_cal, _ = make_L()
    al_g, th_g, _ = run_H(L_cal, BigInt(72)//BigInt(100), BigInt(525)//BigInt(1000), BigInt(195)//BigInt(1000), BigInt(345)//BigInt(1000), 48)
    require(al_g == BigInt(80000747792689)//BigInt(250000000000000), "Gu calibration alpha")
    require(th_g == BigInt(532974468739681)//BigInt(500000000000000), "Gu calibration theta")

    res = verify_cert(cert, true)

    # 5 Forged Negative Controls (all MUST throw VerificationError!)
    neg_passed = 0
    function check_neg(name::String, fn)
        threw = false
        try
            fn()
        catch e
            if e isa VerificationError
                threw = true
            else
                rethrow(e)
            end
        end
        require(threw, "Negative control unexpectedly passed: " * name)
        neg_passed += 1
    end

    # NC1: Overtight target base 3421997330 / 10^9
    check_neg("NC1_overtight_target", () -> mpfr_audit_L_and_exp(Dict{Rational{BigInt}, Rational{BigInt}}(), res.c_star, BigInt(3421997330)//BigInt(10)^9))

    # NC2: Biased L(t) caught by MPFR directed log
    check_neg("NC2_biased_L", () -> begin
        Lb, cb = make_L(-(BigInt(1)//BigInt(10)^10))
        Lb(BigInt(3)//BigInt(2))
        mpfr_audit_L_and_exp(cb, res.c_star, res.target_base)
    end)

    # NC3: JSON float rejected by strict parser
    check_neg("NC3_json_float_rejected", () -> parse_json_strict("{\"x\": 3.422}"))

    # NC4: Truncated OI_intervals rejected
    c4 = deepcopy(cert)
    pop!(c4["offdiag_anticycle"]["OI_intervals"])
    check_neg("NC4_truncated_intervals", () -> verify_cert(c4, false))

    # NC5: Overstepped Delta breaks Eq 3.11
    check_neg("NC5_overstepped_delta", () -> begin
        aO = parse_rat(cert["offdiag_anticycle"]["a_O"], "aO")
        bO = parse_rat(cert["offdiag_anticycle"]["b_O"], "bO")
        w0, A0, _, C0, _ = ub_start(L_cal, aO, bO, BigInt(1)//BigInt(2), BigInt(345)//BigInt(1000))
        ub_step(L_cal, w0, A0, bO, C0, BigInt(1)//BigInt(2), BigInt(35)//BigInt(100), BigInt(6)//BigInt(10), BigInt(6)//BigInt(10), BigInt(1)//BigInt(10)^12)
    end)

    require(neg_passed == 5, "Expected 5 rejected negative controls")
    elapsed_ms = div(time_ns() - t0, 1_000_000)
    println("ENGINE2_JULIA_PASS")
    println("  constant          = C_17a")
    println("  c_star            = ", numerator(res.c_star), "/", denominator(res.c_star))
    println("  target_base       = ", numerator(res.target_base), "/", denominator(res.target_base))
    println("  exp_lo (60d flr)  = ", fmt_bf_dec(res.exp_lo, 60, false))
    println("  exp_hi (60d ceil) = ", fmt_bf_dec(res.exp_hi, 60, true))
    println("  weight_steps      = ", res.steps)
    println("  cached_L_audited  = ", res.cached_L)
    println("  gu2026_calib      = PASS")
    println("  negative_controls = ", neg_passed, "/5 REJECTED")
    println("  elapsed_ms        = ", elapsed_ms)
end

run_main()
