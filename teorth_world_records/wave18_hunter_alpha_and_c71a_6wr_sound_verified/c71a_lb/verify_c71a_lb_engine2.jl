#=
Independent Engine 2 Verifier (Julia 256-bit GNU MPFR Directed-Rounding Taylor Models)
for C_71a Lower Bound World Record #50:
    C_71 >= C_mon > 65218511676814 / 10^13 = 6.5218511676814

Zero @assert statements; every check uses explicit `require!`.
Zero float literals and zero Float64 conversions in code.
Zero shared implementation with Engine 1 (Python stdlib integer intervals):
  - Uses GNU MPFR hardware-backed arbitrary-precision `BigFloat` (precision = 256 bits)
    with explicit IEEE/MPFR directed rounding (`RoundDown` / `RoundUp`).
  - Independently builds and verifies the 9-variable AG(2,3) core L, duality, and counts.
  - Independently verifies the 15-variable monotone seed G_0 over all 2^15 = 32768 inputs.
  - Independently calibrates against [Num2026] and [Vat2026].
  - Independently certifies all 6 theorem conditions across all exact rational sub-intervals.
  - Runs 9 forged negative controls including Referee #12B Probes P1, P2, P3 (all rejected).
=#

using Distributed

setprecision(BigFloat, 256)

struct VerifyFail <: Exception
    msg::String
end

function require!(cond::Bool, msg::String)
    cond || throw(VerifyFail(msg))
    return nothing
end

# ---------------------------------------------------------------------------
# Minimal Zero-Dependency Exact JSON Parser (reads only strings, ints, lists, dicts)
# Rejects any JSON floating-point literal immediately!
# ---------------------------------------------------------------------------
function parse_json_strict(s::String)
    i = firstindex(s)
    n = lastindex(s)
    function skip_ws()
        while i <= n && s[i] in (' ', '\t', '\r', '\n')
            i = nextind(s, i)
        end
    end
    function parse_val()
        skip_ws()
        require!(i <= n, "Unexpected EOF in JSON.")
        c = s[i]
        if c == '{'
            i = nextind(s, i)
            d = Dict{String, Any}()
            skip_ws()
            if s[i] == '}'
                i = nextind(s, i)
                return d
            end
            while true
                k = parse_str()
                skip_ws()
                require!(s[i] == ':', "Expected ':' in JSON object.")
                i = nextind(s, i)
                d[k] = parse_val()
                skip_ws()
                if s[i] == '}'
                    i = nextind(s, i)
                    return d
                end
                require!(s[i] == ',', "Expected ',' in JSON object.")
                i = nextind(s, i)
            end
        elseif c == '['
            i = nextind(s, i)
            arr = Any[]
            skip_ws()
            if s[i] == ']'
                i = nextind(s, i)
                return arr
            end
            while true
                push!(arr, parse_val())
                skip_ws()
                if s[i] == ']'
                    i = nextind(s, i)
                    return arr
                end
                require!(s[i] == ',', "Expected ',' in JSON array.")
                i = nextind(s, i)
            end
        elseif c == '"'
            return parse_str()
        elseif c == '-' || isdigit(c)
            start_i = i
            if c == '-'
                i = nextind(s, i)
            end
            while i <= n && isdigit(s[i])
                i = nextind(s, i)
            end
            if i <= n && (s[i] == '.' || s[i] == 'e' || s[i] == 'E')
                throw(VerifyFail("Forbidden floating-point literal in JSON certificate!"))
            end
            return parse(BigInt, s[start_i:prevind(s, i)])
        else
            throw(VerifyFail("Unsupported JSON token starting with '$(c)'."))
        end
    end
    function parse_str()
        skip_ws()
        require!(s[i] == '"', "Expected '\"' in JSON string.")
        i = nextind(s, i)
        buf = IOBuffer()
        while i <= n && s[i] != '"'
            if s[i] == '\\'
                i = nextind(s, i)
                write(buf, s[i])
            else
                write(buf, s[i])
            end
            i = nextind(s, i)
        end
        require!(i <= n && s[i] == '"', "Unterminated JSON string.")
        i = nextind(s, i)
        return String(take!(buf))
    end
    return parse_val()
end

function parse_rat(s::String)::Rational{BigInt}
    parts = split(s, "/")
    require!(length(parts) == 2, "Expected exact rational 'num/den', got $s.")
    return parse(BigInt, parts[1]) // parse(BigInt, parts[2])
end

# ---------------------------------------------------------------------------
# 256-bit GNU MPFR Directed-Rounding Interval Type
# ---------------------------------------------------------------------------
struct Iv
    lo::BigFloat
    hi::BigFloat
end

@inline bf_down(f::Function) = setrounding(f, BigFloat, RoundDown)
@inline bf_up(f::Function) = setrounding(f, BigFloat, RoundUp)

function iv_rat(r::Rational{BigInt})::Iv
    p = BigFloat(numerator(r))
    q = BigFloat(denominator(r))
    return Iv(bf_down(() -> p / q), bf_up(() -> p / q))
end

iv_int(n::Integer)::Iv = Iv(BigFloat(n), BigFloat(n))
const ZERO_IV = Iv(BigFloat(0), BigFloat(0))
const ONE_IV = Iv(BigFloat(1), BigFloat(1))
const HALF_IV = Iv(ldexp(BigFloat(1), -1), ldexp(BigFloat(1), -1))

function fmt_bf(x::BigFloat, digits::Int = 12; round_up::Bool = false)::String
    sgn = x < 0 ? "-" : ""
    scale = BigInt(10)^digits
    away = (x >= 0 && round_up) || (x < 0 && !round_up)
    prod = away ? bf_up(() -> abs(x) * BigFloat(scale)) : bf_down(() -> abs(x) * BigFloat(scale))
    scaled = away ? ceil(BigInt, prod) : floor(BigInt, prod)
    ip = div(scaled, scale)
    fp = mod(scaled, scale)
    return string(sgn, ip, ".", lpad(string(fp), digits, '0'))
end

fmt_iv(iv::Iv, digits::Int = 12)::String = string("[", fmt_bf(iv.lo, digits; round_up=false), ", ", fmt_bf(iv.hi, digits; round_up=true), "]")

iv_add(x::Iv, y::Iv)::Iv = Iv(bf_down(() -> x.lo + y.lo), bf_up(() -> x.hi + y.hi))
iv_sub(x::Iv, y::Iv)::Iv = Iv(bf_down(() -> x.lo - y.hi), bf_up(() -> x.hi - y.lo))
iv_neg(x::Iv)::Iv = Iv(-x.hi, -x.lo)
iv_scale(x::Iv, k::Int)::Iv = k >= 0 ? Iv(bf_down(() -> x.lo * k), bf_up(() -> x.hi * k)) :
                                        Iv(bf_down(() -> x.hi * k), bf_up(() -> x.lo * k))
iv_pow2(x::Iv, s::Int)::Iv = Iv(ldexp(x.lo, s), ldexp(x.hi, s))

function iv_mul(x::Iv, y::Iv)::Iv
    if x.lo >= 0
        if y.lo >= 0
            return Iv(bf_down(() -> x.lo * y.lo), bf_up(() -> x.hi * y.hi))
        elseif y.hi <= 0
            return Iv(bf_down(() -> x.hi * y.lo), bf_up(() -> x.lo * y.hi))
        else
            return Iv(bf_down(() -> x.hi * y.lo), bf_up(() -> x.hi * y.hi))
        end
    elseif x.hi <= 0
        if y.lo >= 0
            return Iv(bf_down(() -> x.lo * y.hi), bf_up(() -> x.hi * y.lo))
        elseif y.hi <= 0
            return Iv(bf_down(() -> x.hi * y.hi), bf_up(() -> x.lo * y.lo))
        else
            return Iv(bf_down(() -> x.lo * y.hi), bf_up(() -> x.lo * y.lo))
        end
    else
        lo = bf_down(() -> min(x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi))
        hi = bf_up(() -> max(x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi))
        return Iv(lo, hi)
    end
end

function iv_sq(x::Iv)::Iv
    if x.lo >= 0
        return Iv(bf_down(() -> x.lo * x.lo), bf_up(() -> x.hi * x.hi))
    elseif x.hi <= 0
        return Iv(bf_down(() -> x.hi * x.hi), bf_up(() -> x.lo * x.lo))
    else
        m = max(-x.lo, x.hi)
        return Iv(BigFloat(0), bf_up(() -> m * m))
    end
end

function iv_div(x::Iv, y::Iv)::Iv
    require!(y.lo > 0 || y.hi < 0, "Interval division across zero.")
    lo = bf_down(() -> min(x.lo / y.lo, x.lo / y.hi, x.hi / y.lo, x.hi / y.hi))
    hi = bf_up(() -> max(x.lo / y.lo, x.lo / y.hi, x.hi / y.lo, x.hi / y.hi))
    return Iv(lo, hi)
end

function iv_sqrt(x::Iv)::Iv
    require!(x.lo >= 0, "Interval sqrt of negative value.")
    return Iv(bf_down(() -> sqrt(x.lo)), bf_up(() -> sqrt(x.hi)))
end

function iv_log2(x::Iv)::Iv
    require!(x.lo > 0, "Interval log2 of non-positive value.")
    return Iv(bf_down(() -> log2(x.lo)), bf_up(() -> log2(x.hi)))
end

const LN2_IV = Iv(bf_down(() -> log(BigFloat(2))), bf_up(() -> log(BigFloat(2))))
const INV_LN2_IV = iv_div(ONE_IV, LN2_IV)
const INV_E_IV = Iv(bf_down(() -> exp(BigFloat(-1))), bf_up(() -> exp(BigFloat(-1))))
const H_MAX_HI = iv_div(INV_E_IV, LN2_IV).hi
const FIFTH_LO = bf_down(() -> BigFloat(1) / BigFloat(5))

# Self-prove 1/5 < e^(-3/2)
require!(iv_div(iv_int(3), LN2_IV).hi < iv_scale(iv_log2(iv_int(5)), 2).lo, "Self-proof 1/5 < e^(-3/2) failed.")

function neg_p_log2_p_pt(p::BigFloat)::Iv
    if p <= 0 || p >= 1
        return ZERO_IV
    end
    lg = iv_log2(Iv(p, p))
    return Iv(bf_down(() -> -p * lg.hi), bf_up(() -> -p * lg.lo))
end

function iv_neg_p_log2_p(p::Iv)::Iv
    require!(p.lo >= 0 && p.hi <= 1, "p out of [0,1].")
    if p.hi <= INV_E_IV.lo
        return Iv(neg_p_log2_p_pt(p.lo).lo, neg_p_log2_p_pt(p.hi).hi)
    elseif p.lo >= INV_E_IV.hi
        return Iv(neg_p_log2_p_pt(p.hi).lo, neg_p_log2_p_pt(p.lo).hi)
    else
        fa = neg_p_log2_p_pt(p.lo)
        fb = neg_p_log2_p_pt(p.hi)
        return Iv(min(fa.lo, fb.lo), H_MAX_HI)
    end
end

iv_h(t::Iv)::Iv = iv_neg_p_log2_p(iv_sq(t))

function h_deriv_pt(u::BigFloat)::Iv
    u == 0 && return ZERO_IV
    au = abs(u)
    u2 = iv_sq(Iv(au, au))
    mag = iv_mul(iv_scale(Iv(au, au), 2), iv_neg(iv_add(iv_log2(u2), INV_LN2_IV)))
    return u > 0 ? mag : iv_neg(mag)
end

function iv_h_deriv(r::Iv)::Iv
    if r.lo == 0 && r.hi == 0
        return ZERO_IV
    elseif r.lo > 0 || r.hi < 0
        return iv_mul(iv_scale(r, -2), iv_add(iv_log2(iv_sq(r)), INV_LN2_IV))
    else
        require!(-r.lo <= FIFTH_LO && r.hi <= FIFTH_LO, "Zero-crossing exceeds 1/5 in iv_h_deriv.")
        return Iv(h_deriv_pt(r.lo).lo, h_deriv_pt(r.hi).hi)
    end
end

function H2_pt(p::BigFloat)::Iv
    if p <= 0 || p >= 1
        return ZERO_IV
    end
    one_m = Iv(bf_down(() -> BigFloat(1) - p), bf_up(() -> BigFloat(1) - p))
    return iv_add(neg_p_log2_p_pt(p), iv_neg_p_log2_p(one_m))
end

function iv_H2(p::Iv)::Iv
    require!(p.lo >= 0 && p.hi <= 1, "p out of [0,1] in iv_H2.")
    if p.hi <= HALF_IV.lo
        return Iv(H2_pt(p.lo).lo, H2_pt(p.hi).hi)
    elseif p.lo >= HALF_IV.hi
        return Iv(H2_pt(p.hi).lo, H2_pt(p.lo).hi)
    else
        ha = H2_pt(p.lo)
        hb = H2_pt(p.hi)
        return Iv(min(ha.lo, hb.lo), BigFloat(1))
    end
end

# ---------------------------------------------------------------------------
# 1st-Order MPFR Taylor Model Algebra on I = [c - h, c + h]
# ---------------------------------------------------------------------------
struct TM
    vc::Iv
    dv::Iv
    rng::Iv
    is_const::Bool
end

function tm_make(vc::Iv, dv::Iv, h_iv::Iv)::TM
    if dv.lo == 0 && dv.hi == 0
        return TM(vc, ZERO_IV, vc, true)
    end
    return TM(vc, dv, iv_add(vc, iv_mul(dv, h_iv)), false)
end

tm_const(c::Iv)::TM = TM(c, ZERO_IV, c, true)
tm_var(c::Iv, h_iv::Iv)::TM = tm_make(c, ONE_IV, h_iv)
tm_add(x::TM, y::TM, h::Iv)::TM = tm_make(iv_add(x.vc, y.vc), iv_add(x.dv, y.dv), h)
tm_sub(x::TM, y::TM, h::Iv)::TM = tm_make(iv_sub(x.vc, y.vc), iv_sub(x.dv, y.dv), h)
tm_neg(x::TM)::TM = TM(iv_neg(x.vc), iv_neg(x.dv), iv_neg(x.rng), x.is_const)
tm_pow2(x::TM, s::Int)::TM = TM(iv_pow2(x.vc, s), iv_pow2(x.dv, s), iv_pow2(x.rng, s), x.is_const)

function tm_mul(x::TM, y::TM, h::Iv)::TM
    if x.is_const && y.is_const
        return tm_const(iv_mul(x.vc, y.vc))
    end
    vc = iv_mul(x.vc, y.vc)
    dv = iv_add(iv_mul(x.dv, y.rng), iv_mul(x.rng, y.dv))
    return tm_make(vc, dv, h)
end

function tm_sq(x::TM, h::Iv)::TM
    x.is_const && return tm_const(iv_sq(x.vc))
    return tm_make(iv_sq(x.vc), iv_scale(iv_mul(x.rng, x.dv), 2), h)
end

function tm_div(x::TM, y::TM, h::Iv)::TM
    vc = iv_div(x.vc, y.vc)
    if x.is_const && y.is_const
        return tm_const(vc)
    end
    main = iv_sub(iv_mul(x.dv, y.vc), iv_mul(x.vc, y.dv))
    wA = bf_up(() -> x.dv.hi - x.dv.lo)
    wB = bf_up(() -> y.dv.hi - y.dv.lo)
    absA = max(abs(x.dv.lo), abs(x.dv.hi))
    absB = max(abs(y.dv.lo), abs(y.dv.hi))
    cross_hi = bf_up(() -> wA * absB + absA * wB)
    rem = iv_mul(h, Iv(-cross_hi, cross_hi))
    dv = iv_div(iv_add(main, rem), iv_sq(y.rng))
    return tm_make(vc, dv, h)
end

function tm_log2(x::TM, h::Iv)::TM
    vc = iv_log2(x.vc)
    x.is_const && return tm_const(vc)
    return tm_make(vc, iv_div(x.dv, iv_mul(x.rng, LN2_IV)), h)
end

function tm_h(x::TM, h::Iv)::TM
    vc = iv_h(x.vc)
    x.is_const && return tm_const(vc)
    return tm_make(vc, iv_mul(iv_h_deriv(x.rng), x.dv), h)
end

function tm_H2_half(x::TM, h::Iv)::TM
    p_c = iv_pow2(iv_add(ONE_IV, x.vc), -1)
    vc = iv_H2(p_c)
    x.is_const && return tm_const(vc)
    ratio = iv_div(iv_sub(ONE_IV, x.rng), iv_add(ONE_IV, x.rng))
    dH2 = iv_pow2(iv_log2(ratio), -1)
    return tm_make(vc, iv_mul(dH2, x.dv), h)
end

# ---------------------------------------------------------------------------
# AG(2,3) Core Verification
# ---------------------------------------------------------------------------
function build_and_verify_core(forged_flip_idx::Int = -1)
    pt(r, c) = 3 * mod(r, 3) + mod(c, 3)
    m_pos = Int[]
    for r in 0:2; push!(m_pos, sum(1 << pt(r, c) for c in 0:2)); end
    for c in 0:2; push!(m_pos, sum(1 << pt(r, c) for r in 0:2)); end
    m_neg = Int[]
    for s in 0:2; push!(m_neg, sum(1 << pt(t, t + s) for t in 0:2)); end
    for s in 0:2; push!(m_neg, sum(1 << pt(t, -t + s) for t in 0:2)); end

    L_tab = zeros(Int, 512)
    gap = Set{Int}()
    for x in 0:511
        nx = 511 ⊻ x
        isp = any((x & m) == m for m in m_pos)
        isn = any((nx & m) == m for m in m_neg)
        require!(!(isp && isn), "Line overlap at $x.")
        if isp
            L_tab[x + 1] = 1
        elseif isn
            L_tab[x + 1] = -1
        else
            push!(gap, x)
        end
    end
    if forged_flip_idx >= 0
        L_tab[forged_flip_idx + 1] = -L_tab[forged_flip_idx + 1]
    end
    for x in 0:511, i in 0:8
        if ((x >> i) & 1) == 0
            y = x | (1 << i)
            require!(L_tab[x + 1] <= L_tab[y + 1], "Core L non-monotone on ($x, $y).")
        end
    end
    require!(count(==(1), L_tab) == 247 && count(==(-1), L_tab) == 247 && length(gap) == 18, "Core counts mismatch.")

    edges = Vector{Tuple{Int, Int, Vector{Int}}}(undef, 9)
    seen = falses(9)
    for x in sort(collect(gap))
        nbrs = [i for i in 0:8 if (x ⊻ (1 << i)) in gap]
        require!(length(nbrs) == 1, "Non-isolated gap vertex $x.")
        i = nbrs[1]
        y = x ⊻ (1 << i)
        if x < y
            sig = [((x >> j) & 1) == 1 ? 1 : -1 for j in 0:8]
            sig[i + 1] = 0
            edges[i + 1] = (x, y, sig)
            seen[i + 1] = true
        end
    end
    require!(all(seen), "Missing gap edge.")

    # Precompute exact uniform WHT of L_tab
    a = copy(L_tab)
    for bit in 0:8
        step = 1 << bit
        for base in 0:(2 * step):(511 - step)
            for j in base:(base + step - 1)
                u0, u1 = a[j + 1], a[j + step + 1]
                a[j + 1] = u0 + u1
                a[j + step + 1] = u1 - u0
            end
        end
    end
    L_hat = [iv_pow2(iv_int(v), -9) for v in a]
    return L_tab, edges, L_hat
end

function basic_WR(C_iv::Iv, L_tab::Vector{Int}, edges, max_j::Int = 17)
    L_hat = copy(L_tab)
    D_hat = zeros(Int, 512)
    for i in 1:9
        x0, x1, _ = edges[i]
        D_hat[x0 + 1] = -1
        D_hat[x1 + 1] = 1
    end
    for bit in 0:8
        step = 1 << bit
        for base in 0:(2 * step):(511 - step)
            for j in base:(base + step - 1)
                u0, u1 = L_hat[j + 1], L_hat[j + step + 1]
                L_hat[j + 1], L_hat[j + step + 1] = u0 + u1, u1 - u0
                w0, w1 = D_hat[j + 1], D_hat[j + step + 1]
                D_hat[j + 1], D_hat[j + step + 1] = w0 + w1, w1 - w0
            end
        end
    end
    L_hat_iv = [iv_pow2(iv_int(v), -9) for v in L_hat]
    D_hat_iv = [iv_pow2(iv_int(v), -9) for v in D_hat]

    m = ZERO_IV
    psi_R = ZERO_IV
    res = Vector{Tuple{Iv, Iv, Iv, Iv}}(undef, max_j + 1)
    for j in 0:max_j
        H_lo, H_hi = BigFloat(0), BigFloat(0)
        for S in 1:511
            if L_hat[S + 1] == 0 && D_hat[S + 1] == 0
                continue
            end
            hS = iv_h(iv_add(L_hat_iv[S + 1], iv_mul(m, D_hat_iv[S + 1])))
            H_lo = bf_down(() -> H_lo + hS.lo)
            H_hi = bf_up(() -> H_hi + hS.hi)
        end
        p_j = iv_pow2(iv_add(iv_int(57), m), -8)
        inner = iv_sub(iv_sub(psi_R, iv_h(m)), iv_scale(iv_sq(m), 16))
        psi_W = iv_add(
            iv_sub(iv_add(Iv(H_lo, H_hi), iv_pow2(iv_int(144), -8)), iv_pow2(iv_scale(C_iv, 266), -8)),
            iv_pow2(iv_scale(inner, 9), -8),
        )
        res[j + 1] = (m, psi_R, p_j, psi_W)
        p2 = iv_sq(p_j)
        p3 = iv_mul(p2, p_j)
        m = iv_sq(p2)
        psi_R = iv_mul(iv_add(iv_add(ONE_IV, p_j), iv_add(p2, p3)), psi_W)
    end
    return res
end

function verify_eq4_self_proof(m_iv::Iv, x_max_iv::Iv, coeff_ub::Iv)::Iv
    # True Cauchy-Schwarz bound: sqrt((1 - m) / (m - m^2)) = 1 / sqrt(m)
    one_m = iv_sub(ONE_IV, m_iv)
    arg = iv_add(iv_sqrt(iv_div(ONE_IV, m_iv)), x_max_iv)
    lhs = iv_mul(iv_mul(m_iv, one_m), iv_add(iv_div(iv_int(3), LN2_IV), iv_scale(iv_log2(arg), 2)))
    require!(lhs.hi < coeff_ub.lo, "Eq. (4) self-proof FAILED: lhs=$(fmt_iv(lhs)) >= ub=$(fmt_iv(coeff_ub)).")
    return lhs
end

const Z_TM = tm_const(ZERO_IV)
const O_TM = tm_const(ONE_IV)
const Q_BASE_TM = tm_const(iv_pow2(ONE_IV, -8))

function eval_N_tm(
    h::Iv,
    xs::Vector{TM},
    edge_specs::Vector{Tuple{TM, TM, TM, Bool}},
    C_tm::TM,
    L_hat_tm::Vector{TM},
    edges,
    x_max_iv::Iv,
    eq4_tm::TM,
)
    vs = [x === Z_TM ? O_TM : tm_sub(O_TM, tm_sq(x, h), h) for x in xs]
    d = fill(Z_TM, 512)
    for i in 1:9
        t_i, a_i, _, _ = edge_specs[i]
        x0, x1, _ = edges[i]
        d[x0 + 1] = tm_sub(t_i, a_i, h)
        d[x1 + 1] = tm_add(t_i, a_i, h)
    end
    for bit in 0:8
        step = 1 << bit
        for base in 0:(2 * step):(511 - step)
            for j in base:(base + step - 1)
                u0, u1 = d[j + 1], d[j + step + 1]
                if u0 === Z_TM && u1 === Z_TM
                    continue
                end
                d[j + 1] = tm_add(u0, u1, h)
                d[j + step + 1] = tm_sub(u1, u0, h)
            end
        end
    end
    f = [tm_add(L_hat_tm[T], tm_pow2(d[T], -9), h) for T in 1:512]
    for bit in 1:8
        x = xs[bit + 1]
        x === Z_TM && continue
        step = 1 << bit
        for base in 0:(2 * step):(511 - step)
            for j in base:(base + step - 1)
                f[j + 1] = tm_add(f[j + 1], tm_mul(x, f[j + step + 1], h), h)
            end
        end
    end
    t0_exact = f[1]
    x0_val = xs[1]
    if x0_val !== Z_TM
        for base in 0:2:510
            f[base + 1] = tm_add(f[base + 1], tm_mul(x0_val, f[base + 2], h), h)
        end
    end
    M = f[1]
    Ps = [f[(1 << i) + 1] for i in 0:8]

    w = fill(O_TM, 512)
    logw = fill(Z_TM, 512)
    log_vs = [v === O_TM ? Z_TM : tm_log2(v, h) for v in vs]
    for bit in 0:8
        v = vs[bit + 1]
        step = 1 << bit
        if v === O_TM
            for S in 0:(step - 1)
                w[(S | step) + 1] = w[S + 1]
                logw[(S | step) + 1] = logw[S + 1]
            end
            continue
        end
        lv = log_vs[bit + 1]
        for S in 0:(step - 1)
            w[(S | step) + 1] = tm_mul(w[S + 1], v, h)
            logw[(S | step) + 1] = tm_add(logw[S + 1], lv, h)
        end
    end

    H_vlo, H_vhi = BigFloat(0), BigFloat(0)
    H_dlo, H_dhi = BigFloat(0), BigFloat(0)
    h_memo = Dict{Tuple{BigFloat, BigFloat, BigFloat, BigFloat, Bool}, Tuple{Iv, Iv}}()
    for S in 1:511
        fS = f[S + 1]
        if fS.vc.lo == 0 && fS.vc.hi == 0 && fS.is_const
            continue
        end
        key_h = (fS.vc.lo, fS.vc.hi, fS.rng.lo, fS.rng.hi, fS.is_const)
        pair_h = get(h_memo, key_h, nothing)
        if pair_h === nothing
            pair_h = (iv_h(fS.vc), fS.is_const ? ZERO_IV : iv_h_deriv(fS.rng))
            h_memo[key_h] = pair_h
        end
        hS_vc, dh_rng = pair_h
        hS = fS.is_const ? tm_const(hS_vc) : tm_make(hS_vc, iv_mul(dh_rng, fS.dv), h)
        term = w[S + 1] === O_TM ? hS : tm_mul(w[S + 1], tm_sub(hS, tm_mul(tm_sq(fS, h), logw[S + 1], h), h), h)
        H_vlo = bf_down(() -> H_vlo + term.vc.lo)
        H_vhi = bf_up(() -> H_vhi + term.vc.hi)
        H_dlo = bf_down(() -> H_dlo + term.dv.lo)
        H_dhi = bf_up(() -> H_dhi + term.dv.hi)
    end
    H_ne = tm_make(Iv(H_vlo, H_vhi), Iv(H_dlo, H_dhi), h)

    oM2 = tm_sub(O_TM, tm_sq(M, h), h)
    sum_vP = Z_TM
    for i in 1:9
        sum_vP = tm_add(sum_vP, tm_mul(vs[i], Ps[i], h), h)
    end
    psi_core = tm_sub(tm_add(H_ne, tm_mul(oM2, tm_add(tm_log2(oM2, h), C_tm, h), h), h), tm_mul(C_tm, sum_vP, h), h)

    H2s = [x === Z_TM ? O_TM : tm_H2_half(x, h) for x in xs]
    sum_H2 = Z_TM
    for h2 in H2s; sum_H2 = tm_add(sum_H2, h2, h); end

    Qs = Vector{TM}(undef, 9)
    psi_edges = Z_TM
    for i in 1:9
        _, _, sig = edges[i]
        Qi = Q_BASE_TM
        for j in 1:9
            if j != i && xs[j] !== Z_TM
                fac = sig[j] == 1 ? tm_add(O_TM, xs[j], h) : tm_sub(O_TM, xs[j], h)
                Qi = tm_mul(Qi, fac, h)
            end
        end
        Qs[i] = Qi
        ei = tm_add(tm_neg(tm_log2(Qi, h)), tm_sub(sum_H2, H2s[i], h), h)
        t_i, a_i, psi_Bi, use_eq4 = edge_specs[i]
        if use_eq4
            abs_hi = max(abs(xs[i].rng.lo), abs(xs[i].rng.hi))
            require!(abs_hi <= x_max_iv.lo, "Eq. (4) |x_i| exceeded x_max at bit $(i-1).")
            m = a_i
            loss = xs[i] === Z_TM ? Z_TM : tm_mul(tm_sq(xs[i], h), eq4_tm, h)
            Pcal = tm_add(
                tm_sub(tm_sub(tm_sub(psi_Bi, tm_mul(C_tm, tm_sub(O_TM, m, h), h), h), tm_h(m, h), h), loss, h),
                tm_mul(tm_sub(O_TM, tm_sq(m, h), h), ei, h),
                h,
            )
        else
            z_i = tm_add(t_i, tm_mul(a_i, xs[i], h), h)
            g_i = tm_sub(O_TM, tm_sq(z_i, h), h)
            va = tm_mul(vs[i], a_i, h)
            va2 = tm_mul(va, a_i, h)
            h_sa = vs[i] === O_TM ? tm_h(a_i, h) : tm_mul(vs[i], tm_sub(tm_h(a_i, h), tm_mul(tm_sq(a_i, h), log_vs[i], h), h), h)
            Pcal = tm_add(
                tm_sub(tm_sub(tm_sub(psi_Bi, tm_mul(g_i, tm_log2(g_i, h), h), h), h_sa, h), tm_mul(C_tm, tm_sub(g_i, va, h), h), h),
                tm_mul(tm_sub(g_i, va2, h), ei, h),
                h,
            )
        end
        psi_edges = tm_add(psi_edges, tm_mul(Qi, Pcal, h), h)
    end
    return M, tm_add(psi_core, psi_edges, h), Ps, Qs, t0_exact
end

function eval_round_tm(h::Iv, b_tm::TM, C_tm::TM, wr, depths::Vector{Int}, end_ks::Vector{Int}, b_sig_set::Set{Int}, L_hat_tm, edges, x_max_iv, eq4_tm)
    U_set = Set([1, 2, 3, 6])
    V_set = Set([4, 5, 7, 8])
    m16_tm, psi16_tm = tm_const(wr[17][1]), tm_const(wr[17][2])
    m17_tm, psi17_tm = tm_const(wr[18][1]), tm_const(wr[18][2])
    specs_W16 = fill((Z_TM, m16_tm, psi16_tm, true), 9)
    specs_W17 = fill((Z_TM, m17_tm, psi17_tm, true), 9)

    cm, cp, cg, ct, ca = Z_TM, Z_TM, Z_TM, Z_TM, O_TM
    for lay in 0:3
        xs_L = [cm; [lay == 3 && (i in b_sig_set) ? b_tm : Z_TM for i in 1:8]]
        ML, pL, PL, _, t0L = eval_N_tm(h, xs_L, specs_W16, C_tm, L_hat_tm, edges, x_max_iv, eq4_tm)
        sg = Z_TM
        if lay == 3
            for i in b_sig_set; sg = tm_add(sg, PL[i + 1], h); end
        end
        ct = tm_add(t0L, tm_mul(PL[1], ct, h), h)
        ca = tm_mul(PL[1], ca, h)
        cp = tm_add(pL, tm_mul(PL[1], cp, h), h)
        cg = tm_add(sg, tm_mul(PL[1], cg, h), h)
        cm = ML
    end
    B0 = (ct, ca, cp, cg)

    function eval_A(xm, ym, yp, yg)
        xs_D = [xm; [(i in U_set) ? b_tm : Z_TM for i in 1:8]]
        specs_D = [(i in V_set) ? (B0[1], B0[2], B0[3], false) : (Z_TM, m17_tm, psi17_tm, true) for i in 0:8]
        MD, pD, PD, QD, t0D = eval_N_tm(h, xs_D, specs_D, C_tm, L_hat_tm, edges, x_max_iv, eq4_tm)
        local pg = Z_TM
        for i in V_set; pg = tm_add(pg, tm_mul(QD[i + 1], B0[4], h), h); end
        for i in U_set; pg = tm_add(pg, PD[i + 1], h); end
        ctA, caA, cmA, cpA, cgA = t0D, PD[1], MD, pD, pg
        for lay in 1:3
            has_Y = (lay == 1 && ym !== Z_TM)
            xs_L = [cmA; [(has_Y && (i in U_set)) ? ym : Z_TM for i in 1:8]]
            ML, pL, PL, _, t0L = eval_N_tm(h, xs_L, specs_W17, C_tm, L_hat_tm, edges, x_max_iv, eq4_tm)
            yp_h = Z_TM
            if has_Y
                for i in U_set; yp_h = tm_add(yp_h, PL[i + 1], h); end
            end
            ctA = tm_add(t0L, tm_mul(PL[1], ctA, h), h)
            caA = tm_mul(PL[1], caA, h)
            cpA = tm_add(tm_add(pL, tm_mul(PL[1], cpA, h), h), tm_mul(yp_h, yp, h), h)
            cgA = tm_add(tm_mul(PL[1], cgA, h), tm_mul(yp_h, yg, h), h)
            cmA = ML
        end
        return ctA, caA, cpA, cgA
    end

    pm, pp, pg = Z_TM, Z_TM, Z_TM
    for n_steps in depths
        xm, xp, xg = Z_TM, Z_TM, Z_TM
        for _ in 1:n_steps
            tA, aA, pA, gA = eval_A(xm, pm, pp, pg)
            MJ, pJ, PJ, QJ, _ = eval_N_tm(h, fill(xm, 9), fill((tA, aA, pA, false), 9), C_tm, L_hat_tm, edges, x_max_iv, eq4_tm)
            sumP, sumQ = Z_TM, Z_TM
            for i in 1:9
                sumP = tm_add(sumP, PJ[i], h)
                sumQ = tm_add(sumQ, QJ[i], h)
            end
            xp = tm_add(pJ, tm_mul(sumP, xp, h), h)
            xg = tm_add(tm_mul(sumQ, gA, h), tm_mul(sumP, xg, h), h)
            xm = MJ
        end
        pm, pp, pg = xm, xp, xg
    end

    cm, cp, cg = pm, pp, pg
    for k in end_ks
        xs_E = [i <= k ? cm : Z_TM for i in 1:9]
        ME, pE, PE, _, _ = eval_N_tm(h, xs_E, specs_W16, C_tm, L_hat_tm, edges, x_max_iv, eq4_tm)
        mult = Z_TM
        for i in 1:k; mult = tm_add(mult, PE[i], h); end
        cp = tm_add(pE, tm_mul(mult, cp, h), h)
        cg = tm_mul(mult, cg, h)
        cm = ME
    end
    lam = tm_div(tm_mul(b_tm, cg, h), cm, h)
    return cm, cp, cg, lam
end

function eval_phi_tm(h::Iv, x::TM, b_mid::TM, A1::TM, A2::TM, A3::TM, delta::TM)::TM
    u = tm_sub(x, b_mid, h)
    u2 = tm_sq(u, h)
    u3 = tm_mul(u2, u, h)
    return tm_sub(tm_add(tm_sub(tm_mul(A1, u, h), tm_mul(A2, u2, h), h), tm_mul(A3, u3, h), h), delta, h)
end

function verify_seed_G0(b_min::Rational{BigInt}, b_max::Rational{BigInt}, exp_mean::Rational{BigInt}, exp_inf::Rational{BigInt})
    N = 1 << 15
    and_mask = ((1 << 11) - 1) << 1
    or_mask = ((1 << 3) - 1) << 12
    tbl = Vector{Int}(undef, N)
    s = 0
    for x in 0:(N - 1)
        v = ((x & 1) != 0 || (((x & and_mask) == and_mask) && ((x & or_mask) != 0))) ? 1 : -1
        tbl[x + 1] = v
        s += v
    end
    m = BigInt(s) // BigInt(N)
    require!(m == exp_mean && b_min < m < b_max, "Seed G_0 mean check failed.")
    piv = 0
    for x in 0:(N - 1), i in 0:14
        if ((x >> i) & 1) == 0
            y = x | (1 << i)
            require!(tbl[x + 1] <= tbl[y + 1], "Seed G_0 non-monotone.")
            if tbl[x + 1] < tbl[y + 1]; piv += 1; end
        end
    end
    inf = BigInt(piv) // BigInt(N >> 1)
    require!(inf == exp_inf, "Seed G_0 influence mismatch.")
    return m, inf
end

function eval_one_subinterval_worker(args)
    (branch, idx, lo_r, hi_r, eks, C_iv, wr, depths, b_sig_set, L_hat, edges, x_max_iv, eq4_iv, b_min_iv, b_max_iv, b_mid_iv, A1_iv, A2_iv, A3_iv, delta_iv) = args
    setprecision(BigFloat, 256)
    L_hat_tm = [tm_const(v) for v in L_hat]
    C_tm = tm_const(C_iv)
    eq4_tm = tm_const(eq4_iv)
    b_mid_tm = tm_const(b_mid_iv)
    A1_tm = tm_const(A1_iv)
    A2_tm = tm_const(A2_iv)
    A3_tm = tm_const(A3_iv)
    delta_tm = tm_const(delta_iv)
    m16_tm, psi16_tm = tm_const(wr[17][1]), tm_const(wr[17][2])
    specs_Z = fill((Z_TM, m16_tm, psi16_tm, true), 9)
    U_set = Set([1, 2, 3, 6])

    mid_iv = iv_rat((lo_r + hi_r) // 2)
    h_hi = bf_up(() -> iv_rat((hi_r - lo_r) // 2).hi + ldexp(BigFloat(1), -240))
    h_iv = Iv(-h_hi, h_hi)
    b_tm = tm_var(mid_iv, h_iv)

    phi_b = eval_phi_tm(h_iv, b_tm, b_mid_tm, A1_tm, A2_tm, A3_tm, delta_tm)
    require!(phi_b.rng.hi < 0, "[$branch #$idx] Phi(b) >= 0.")

    M_tm, psi_tm, _, lam_tm = eval_round_tm(h_iv, b_tm, C_tm, wr, depths, eks, b_sig_set, L_hat_tm, edges, x_max_iv, eq4_tm)
    require!(b_min_iv.hi <= M_tm.rng.lo && M_tm.rng.hi <= b_max_iv.lo, "[$branch #$idx] Invariance FAILED.")
    require!(lam_tm.rng.lo > 0 && lam_tm.rng.hi <= 1, "[$branch #$idx] Contraction FAILED: lam=$(fmt_bf(lam_tm.rng.hi, 12)).")

    phi_M = eval_phi_tm(h_iv, M_tm, b_mid_tm, A1_tm, A2_tm, A3_tm, delta_tm)
    D_tm = tm_add(tm_div(psi_tm, M_tm, h_iv), tm_sub(phi_M, tm_mul(lam_tm, phi_b, h_iv), h_iv), h_iv)
    require!(D_tm.rng.lo > 0, "[$branch #$idx] Positive drift FAILED.")

    neg_b = tm_neg(b_tm)
    xs_Z = [Z_TM; [(i in U_set) ? b_tm : neg_b for i in 1:8]]
    MZ, pZ, _, _, _ = eval_N_tm(h_iv, xs_Z, specs_Z, C_tm, L_hat_tm, edges, x_max_iv, eq4_tm)
    require!(MZ.rng.lo <= 0 && MZ.rng.hi >= 0 && pZ.rng.lo > 0, "[$branch #$idx] Closing gate Z FAILED.")
    return (phi_b.rng.hi, lam_tm.rng.hi, D_tm.rng.lo, pZ.rng.lo)
end

function validate_cert_schema(cert::Dict{String, Any}; check_improvement_equality::Bool = false)
    require!(get(cert, "constant", "") == "C_71a", "Invalid constant field.")
    require!(haskey(cert, "name") && cert["name"] isa String && !isempty(strip(cert["name"])), "Missing cert name.")
    require!(haskey(cert, "epistemic_tier") && cert["epistemic_tier"] isa String && !isempty(strip(cert["epistemic_tier"])), "Missing epistemic_tier.")
    require!(haskey(cert, "baseline_record_ref") && cert["baseline_record_ref"] isa String && !isempty(strip(cert["baseline_record_ref"])), "Missing baseline_record_ref.")
    require!(haskey(cert, "core_construction") && cert["core_construction"] isa String && occursin("AG(2,3)", cert["core_construction"]), "Invalid core_construction.")

    C_r = parse_rat(cert["target_C_rational"])
    base_r = parse_rat(cert["baseline_record_rational"])
    imp_r = parse_rat(cert["strict_improvement_rational"])
    require!(C_r > base_r && imp_r > 0, "Target C does not strictly beat baseline.")
    if check_improvement_equality
        require!(C_r - base_r == imp_r, "strict_improvement_rational mismatch.")
    end

    spine = get(cert, "basic_spine_indices", nothing)
    require!(spine isa Dict{String, Any}, "Missing basic_spine_indices.")
    require!(
        length(spine) == 4 &&
        get(spine, "j_B", -1) == 16 && get(spine, "j_A", -1) == 17 &&
        get(spine, "j_E", -1) == 16 && get(spine, "j_Z", -1) == 16,
        "basic_spine_indices mismatch.",
    )
    require!(Int[Int(x) for x in cert["D_signal_bits_U"]] == [1, 2, 3, 6], "D_signal_bits_U mismatch.")
    require!(Int[Int(x) for x in cert["D_inner_B_edges_V"]] == [4, 5, 7, 8], "D_inner_B_edges_V mismatch.")
    require!(Int(cert["A_Y_layer"]) == 1, "A_Y_layer mismatch.")
    require!(Int[Int(x) for x in cert["A_Y_bits_U"]] == [1, 2, 3, 6], "A_Y_bits_U mismatch.")

    b_sig_raw = cert["inner_gate_B_signal_bits"]
    require!(b_sig_raw isa Vector && !isempty(b_sig_raw), "inner_gate_B_signal_bits must be non-empty.")
    b_sig_vec = Int[Int(x) for x in b_sig_raw]
    require!(
        all(x -> 1 <= x <= 8, b_sig_vec) && b_sig_vec == sort(unique(b_sig_vec)),
        "Invalid inner_gate_B_signal_bits (must be non-empty sorted unique subset of {1..8}): $(b_sig_vec).",
    )

    depths = Int[Int(x) for x in cert["tower_depths"]]
    require!(!isempty(depths) && all(d -> d >= 1, depths), "Invalid tower_depths.")
    for k_key in ("hi_end_ks", "lo_end_ks")
        ks = Int[Int(x) for x in cert[k_key]]
        require!(!isempty(ks) && all(k -> 1 <= k <= 9, ks), "Invalid $k_key.")
    end

    seed = cert["seed_G0"]
    require!(seed isa Dict{String, Any} && Int(seed["n_vars"]) == 15, "Invalid seed_G0.n_vars.")
    require!(seed["formula"] isa String && !isempty(strip(seed["formula"])), "Missing seed_G0.formula.")

    prec = Int(cert["interval_precision_bits"])
    require!(1 <= prec <= 256, "Invalid interval_precision_bits=$prec.")
    return nothing
end

function run_cert(cert::Dict{String, Any}; forged_flip_idx::Int = -1, verbose::Bool = true, use_parallel::Bool = false, check_improvement_equality::Bool = false)
    validate_cert_schema(cert; check_improvement_equality=check_improvement_equality)
    L_tab, edges, L_hat = build_and_verify_core(forged_flip_idx)
    C_r = parse_rat(cert["target_C_rational"])
    C_iv = iv_rat(C_r)
    b_min_r = parse_rat(cert["invariant_interval"]["b_min"])
    b_star_r = parse_rat(cert["invariant_interval"]["b_star"])
    b_max_r = parse_rat(cert["invariant_interval"]["b_max"])
    b_mid_r = parse_rat(cert["invariant_interval"]["b_mid"])
    require!(b_min_r < b_star_r < b_max_r, "Invalid interval ordering.")
    require!(b_min_r < b_mid_r < b_max_r, "Invalid b_mid outside (b_min, b_max).")
    b_min_iv, b_max_iv = iv_rat(b_min_r), iv_rat(b_max_r)
    b_mid_iv = iv_rat(b_mid_r)
    A1_iv = iv_rat(parse_rat(cert["lyapunov_polynomial_phi"]["A1"]))
    A2_iv = iv_rat(parse_rat(cert["lyapunov_polynomial_phi"]["A2"]))
    A3_iv = iv_rat(parse_rat(cert["lyapunov_polynomial_phi"]["A3"]))
    delta_iv = iv_rat(parse_rat(cert["lyapunov_polynomial_phi"]["delta"]))
    x_max_iv = iv_rat(parse_rat(cert["eq4_private_loss_bound"]["x_abs_max"]))
    eq4_iv = iv_rat(parse_rat(cert["eq4_private_loss_bound"]["coeff_upper_bound"]))

    verify_seed_G0(b_min_r, b_max_r, parse_rat(cert["seed_G0"]["expected_mean_rational"]), parse_rat(cert["seed_G0"]["expected_influence_rational"]))
    wr = basic_WR(C_iv, L_tab, edges, 17)
    eq4_lhs_16 = verify_eq4_self_proof(wr[17][1], x_max_iv, eq4_iv)
    eq4_lhs_17 = verify_eq4_self_proof(wr[18][1], x_max_iv, eq4_iv)

    depths = Int[Int(x) for x in cert["tower_depths"]]
    b_sig_set = Set{Int}(Int[Int(x) for x in cert["inner_gate_B_signal_bits"]])
    hi_ks = Int[Int(x) for x in cert["hi_end_ks"]]
    lo_ks = Int[Int(x) for x in cert["lo_end_ks"]]
    n_hi = Int(cert["subdivision"]["n_sub_hi"])
    n_lo = Int(cert["subdivision"]["n_sub_lo"])
    require!(n_hi >= 1 && n_lo >= 1, "Subdivision counts must be >= 1 (got n_sub_hi=$n_hi, n_sub_lo=$n_lo).")

    sub_specs = Tuple{String, Int, Rational{BigInt}, Rational{BigInt}, Vector{Int}}[]
    for idx in 0:(n_hi - 1)
        push!(sub_specs, ("hi", idx, b_min_r + (b_star_r - b_min_r) * (BigInt(idx) // BigInt(n_hi)),
                          b_min_r + (b_star_r - b_min_r) * (BigInt(idx + 1) // BigInt(n_hi)), hi_ks))
    end
    for idx in 0:(n_lo - 1)
        push!(sub_specs, ("lo", idx, b_star_r + (b_max_r - b_star_r) * (BigInt(idx) // BigInt(n_lo)),
                          b_star_r + (b_max_r - b_star_r) * (BigInt(idx + 1) // BigInt(n_lo)), lo_ks))
    end

    # Explicit contiguous exact union coverage check over [b_min, b_star] U [b_star, b_max] = [b_min, b_max]
    require!(length(sub_specs) == n_hi + n_lo, "Sub-interval count mismatch.")
    require!(sub_specs[1][3] == b_min_r, "Coverage gap at b_min.")
    require!(sub_specs[n_hi][4] == b_star_r, "Coverage gap at hi/b_star.")
    require!(sub_specs[n_hi + 1][3] == b_star_r, "Coverage gap at lo/b_star.")
    require!(sub_specs[end][4] == b_max_r, "Coverage gap at b_max.")
    for k in 1:length(sub_specs)
        require!(sub_specs[k][3] < sub_specs[k][4], "Degenerate sub-interval #$k.")
        if k < length(sub_specs)
            require!(sub_specs[k][4] == sub_specs[k + 1][3], "Coverage gap between sub-intervals $k and $(k + 1).")
        end
    end

    # Fast exact global precondition: verify Phi(b) < 0 across every sub-interval first
    b_mid_tm = tm_const(b_mid_iv)
    A1_tm, A2_tm, A3_tm, delta_tm = tm_const(A1_iv), tm_const(A2_iv), tm_const(A3_iv), tm_const(delta_iv)
    for (branch, idx, lo_r, hi_r, _) in sub_specs
        mid_iv = iv_rat((lo_r + hi_r) // 2)
        h_hi = bf_up(() -> iv_rat((hi_r - lo_r) // 2).hi + ldexp(BigFloat(1), -240))
        h_iv = Iv(-h_hi, h_hi)
        phi_chk = eval_phi_tm(h_iv, tm_var(mid_iv, h_iv), b_mid_tm, A1_tm, A2_tm, A3_tm, delta_tm)
        require!(phi_chk.rng.hi < 0, "[$branch #$idx] Phi(b) >= 0.")
    end

    # Boundary-first permutation of the exact same 160-subinterval partition
    prio = Int[]
    for p in (1, n_hi, n_hi + 1, n_hi + n_lo)
        if 1 <= p <= length(sub_specs) && !(p in prio)
            push!(prio, p)
        end
    end
    ordered = [sub_specs[p] for p in prio]
    for (i, s) in enumerate(sub_specs)
        !(i in prio) && push!(ordered, s)
    end

    tasks = [
        (branch, idx, lo_r, hi_r, eks, C_iv, wr, depths, b_sig_set, L_hat, edges, x_max_iv, eq4_iv, b_min_iv, b_max_iv, b_mid_iv, A1_iv, A2_iv, A3_iv, delta_iv)
        for (branch, idx, lo_r, hi_r, eks) in ordered
    ]

    min_delta = BigFloat(Inf)
    max_lam = BigFloat(-Inf)
    max_phi = BigFloat(-Inf)
    min_psiZ = BigFloat(Inf)

    if use_parallel && nworkers() > 1
        # Evaluate in chunks of 32 for live progress flushing
        chunk_sz = 32
        done = 0
        for st in 1:chunk_sz:length(tasks)
            en = min(st + chunk_sz - 1, length(tasks))
            res_chunk = pmap(eval_one_subinterval_worker, tasks[st:en])
            for (phi_hi, lam_hi, d_lo, z_lo) in res_chunk
                max_phi = max(max_phi, phi_hi)
                max_lam = max(max_lam, lam_hi)
                min_delta = min(min_delta, d_lo)
                min_psiZ = min(min_psiZ, z_lo)
            end
            done = en
            if verbose
                println("    ... verified $done/$(length(tasks)) sub-intervals (MPFR x$(nworkers()) processes)")
                flush(stdout)
            end
        end
    else
        for (step_i, t) in enumerate(tasks)
            phi_hi, lam_hi, d_lo, z_lo = eval_one_subinterval_worker(t)
            max_phi = max(max_phi, phi_hi)
            max_lam = max(max_lam, lam_hi)
            min_delta = min(min_delta, d_lo)
            min_psiZ = min(min_psiZ, z_lo)
            if verbose && (step_i == 1 || step_i % 32 == 0 || step_i == length(tasks))
                println("    ... verified $step_i/$(length(tasks)) sub-intervals")
                flush(stdout)
            end
        end
    end

    return (max_phi, max_lam, min_delta, min_psiZ, length(sub_specs), eq4_lhs_16, eq4_lhs_17)
end

function main()
    t0 = time()
    cert_path = joinpath(@__DIR__, "c71a_lb_cert.json")
    cert = parse_json_strict(read(cert_path, String))
    out_buf = IOBuffer()
    function logln(s::String)
        println(s)
        flush(stdout)
        println(out_buf, s)
    end

    logln("=== ENGINE 2: JULIA 256-BIT MPFR DIRECTED-ROUNDING VERIFIER (C_71a WR #50, workers=$(nworkers())) ===")

    # Calibration check ([Num2026] & [Vat2026])
    L_tab, edges, _ = build_and_verify_core()
    w0_lo = basic_WR(iv_rat(BigInt(6521845710923046575) // BigInt(10)^18), L_tab, edges, 0)[1][4]
    w0_hi = basic_WR(iv_rat(BigInt(6521845710923046576) // BigInt(10)^18), L_tab, edges, 0)[1][4]
    require!(w0_lo.lo > 0 && w0_hi.hi < 0, "[Num2026] calibration failed.")
    w17_lo = basic_WR(iv_rat(BigInt(6521851167347822397) // BigInt(10)^18), L_tab, edges, 17)[18][4]
    w17_hi = basic_WR(iv_rat(BigInt(6521851167347822398) // BigInt(10)^18), L_tab, edges, 17)[18][4]
    require!(w17_lo.lo > 0 && w17_hi.hi < 0, "[Vat2026] calibration failed.")
    logln("  [CALIBRATION PASS] [Num2026] & [Vat2026] 18-digit brackets reproduced in 256-bit MPFR.")

    max_phi, max_lam, min_delta, min_psiZ, n_subs, eq4_16, eq4_17 = run_cert(cert; verbose=true, use_parallel=true, check_improvement_equality=true)
    C_r = parse_rat(cert["target_C_rational"])
    logln("  [ENGINE 2 PASS] C = $C_r across $n_subs 256-bit MPFR sub-intervals:")
    logln("    Eq. (4) LHS j=16 = $(fmt_iv(eq4_16, 12)) < 4/125")
    logln("    Eq. (4) LHS j=17 = $(fmt_iv(eq4_17, 12)) < 4/125")
    logln("    max Phi(b)       = $(fmt_bf(max_phi, 12; round_up=true)) < 0")
    logln("    max lam(b)       = $(fmt_bf(max_lam, 12; round_up=true)) <= 1")
    logln("    min Delta(b)     = $(fmt_bf(min_delta, 12; round_up=false)) > 0")
    logln("    min Psi(Z)       = $(fmt_bf(min_psiZ, 12; round_up=false)) > 0")

    # 9 Forged Negative Controls (incl. Referee #12B Probes P1, P2, P3)
    logln("\n=== ENGINE 2: RUNNING 9 FORGED NEGATIVE CONTROLS (INCL. PROBES P1/P2/P3) ===")
    ncs = [
        ("NC1_impossible_C", c -> (c["target_C_rational"] = "6521851167690/1000000000000"), -1),
        ("NC2_above_peak_C", c -> (c["target_C_rational"] = "65218511676816/10000000000000"), -1),
        ("NC3_broken_invariance", c -> (c["invariant_interval"]["b_max"] = "45000/100000000"), -1),
        ("NC4_violated_Phi_le_0", c -> (c["lyapunov_polynomial_phi"]["delta"] = "50/1000000"), -1),
        ("NC5_violated_lambda_gt_1", c -> (c["tower_depths"] = Any[8, 8, 8, 7]), -1),
        ("NC6_forged_nonmonotone_core", c -> nothing, 0),
        ("NC7_P1_eq4_coeff_31868e_6", c -> (c["eq4_private_loss_bound"]["coeff_upper_bound"] = "31868/1000000"), -1),
        ("NC8_P2_n_sub_hi_zero", c -> (c["subdivision"]["n_sub_hi"] = BigInt(0)), -1),
        ("NC9_P3_illegal_bit0_in_B", c -> (c["inner_gate_B_signal_bits"] = Any[BigInt(0), BigInt(1), BigInt(2), BigInt(3), BigInt(4), BigInt(5), BigInt(6)]), -1),
    ]
    for (name, mut, flip_idx) in ncs
        c2 = deepcopy(cert)
        mut(c2)
        rejected = false
        reason = ""
        try
            run_cert(c2; forged_flip_idx=flip_idx, verbose=false, use_parallel=false)
        catch e
            if e isa VerifyFail
                rejected = true
                reason = e.msg
            else
                rethrow(e)
            end
        end
        require!(rejected, "ENGINE 2 NEGATIVE CONTROL FAILED TO REJECT: $name")
        logln("  [NEG-CTRL REJECTED] $(rpad(name, 30)) | $reason")
    end
    dt = round(Int, time() - t0)
    logln("\nENGINE 2 COMPLETE: ALL CHECKS + 9/9 NEGATIVE CONTROLS PASSED in $(dt)s.")
    write(joinpath(@__DIR__, "engine2_receipt.txt"), String(take!(out_buf)))
end

if abspath(PROGRAM_FILE) == (@__FILE__) && myid() == 1
    if nworkers() == 1
        pids = addprocs(4)
        this_file = abspath(@__FILE__)
        @everywhere pids include($this_file)
    end
    main()
end
