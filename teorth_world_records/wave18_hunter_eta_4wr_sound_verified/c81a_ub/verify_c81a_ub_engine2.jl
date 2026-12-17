#!/usr/bin/env julia
#=
Engine 2 Independent Pure-Exact-Rational Verifier for C_81a Upper Bound (Brun's Constant).

Zero external packages, zero floating-point types/literals, zero BigFloat/setrounding,
zero @assert, zero hardcoded OS paths. Uses ONLY Julia Core/Base BigInt and Rational{BigInt}
plus exact integer isqrt(BigInt).

Verifies C_81a < 2076098/1000000 = 2.076098 (beating live SOTA [Tir2026-81a] < 2.076299*,
actual 2.0762963712, by > 1.99e-4) under the exact same ERH [OAI26e] + Chaffin/[PT2018]
finite prefix basis as [Gu2026] and [Tir2026-81a].
=#

struct CertRejectError <: Exception
    msg::String
end

@inline function req(cond::Bool, msg::String)
    cond || throw(CertRejectError(msg))
    return nothing
end

# ---------------------------------------------------------------------------
# Strict Zero-Float, Zero-Duplicate-Key Recursive-Descent JSON Parser
# ---------------------------------------------------------------------------
mutable struct JsonScanner
    s::String
    pos::Int
    len::Int
end

function skip_ws!(sc::JsonScanner)
    while sc.pos <= sc.len
        c = sc.s[sc.pos]
        if c == ' ' || c == '\t' || c == '\r' || c == '\n'
            sc.pos = nextind(sc.s, sc.pos)
        else
            break
        end
    end
end

function parse_json_string!(sc::JsonScanner)::String
    req(sc.pos <= sc.len && sc.s[sc.pos] == '"', "expected string quote")
    sc.pos = nextind(sc.s, sc.pos)
    buf = IOBuffer()
    while sc.pos <= sc.len
        c = sc.s[sc.pos]
        if c == '"'
            sc.pos = nextind(sc.s, sc.pos)
            return String(take!(buf))
        elseif c == '\\'
            sc.pos = nextind(sc.s, sc.pos)
            req(sc.pos <= sc.len, "unterminated escape in JSON string")
            esc = sc.s[sc.pos]
            sc.pos = nextind(sc.s, sc.pos)
            if esc == '"' || esc == '\\' || esc == '/'
                write(buf, esc)
            elseif esc == 'b'
                write(buf, '\b')
            elseif esc == 'f'
                write(buf, '\f')
            elseif esc == 'n'
                write(buf, '\n')
            elseif esc == 'r'
                write(buf, '\r')
            elseif esc == 't'
                write(buf, '\t')
            elseif esc == 'u'
                code = 0
                for _ in 1:4
                    req(sc.pos <= sc.len, "short \\u escape")
                    h = sc.s[sc.pos]
                    sc.pos = nextind(sc.s, sc.pos)
                    d = ('0' <= h <= '9') ? (Int(h) - Int('0')) :
                        ('a' <= h <= 'f') ? (Int(h) - Int('a') + 10) :
                        ('A' <= h <= 'F') ? (Int(h) - Int('A') + 10) :
                        throw(CertRejectError("invalid hex in \\u escape"))
                    code = (code << 4) + d
                end
                write(buf, Char(code))
            else
                throw(CertRejectError("invalid escape char in JSON string"))
            end
        else
            req(UInt32(c) >= 0x20, "unescaped control character in JSON string")
            write(buf, c)
            sc.pos = nextind(sc.s, sc.pos)
        end
    end
    throw(CertRejectError("unterminated JSON string"))
end

function parse_json_int!(sc::JsonScanner)::BigInt
    start_pos = sc.pos
    if sc.pos <= sc.len && sc.s[sc.pos] == '-'
        sc.pos = nextind(sc.s, sc.pos)
    end
    digit_start = sc.pos
    req(sc.pos <= sc.len && '0' <= sc.s[sc.pos] <= '9', "expected digit in JSON integer")
    if sc.s[sc.pos] == '0'
        sc.pos = nextind(sc.s, sc.pos)
        if sc.pos <= sc.len
            nxt = sc.s[sc.pos]
            if '0' <= nxt <= '9'
                throw(CertRejectError("leading zero in JSON number"))
            end
        end
    else
        while sc.pos <= sc.len && '0' <= sc.s[sc.pos] <= '9'
            sc.pos = nextind(sc.s, sc.pos)
        end
    end
    # Strictly reject ANY decimal point or scientific exponent (lowercase or uppercase)
    if sc.pos <= sc.len
        nxt = sc.s[sc.pos]
        if nxt == '.' || nxt == 'e' || nxt == 'E'
            throw(CertRejectError("JSON float/scientific literal forbidden"))
        end
    end
    tok = sc.s[start_pos:prevind(sc.s, sc.pos)]
    req(length(tok) > 0 && digit_start <= prevind(sc.s, sc.pos), "empty integer token")
    return parse(BigInt, tok)
end

function parse_json_value!(sc::JsonScanner)::Any
    skip_ws!(sc)
    req(sc.pos <= sc.len, "unexpected EOF in JSON")
    c = sc.s[sc.pos]
    if c == '{'
        sc.pos = nextind(sc.s, sc.pos)
        obj = Dict{String, Any}()
        skip_ws!(sc)
        if sc.pos <= sc.len && sc.s[sc.pos] == '}'
            sc.pos = nextind(sc.s, sc.pos)
            return obj
        end
        while true
            skip_ws!(sc)
            k = parse_json_string!(sc)
            req(!haskey(obj, k), "Duplicate JSON key forbidden: " * k)
            skip_ws!(sc)
            req(sc.pos <= sc.len && sc.s[sc.pos] == ':', "expected ':' in JSON object")
            sc.pos = nextind(sc.s, sc.pos)
            v = parse_json_value!(sc)
            obj[k] = v
            skip_ws!(sc)
            req(sc.pos <= sc.len, "unterminated JSON object")
            sep = sc.s[sc.pos]
            if sep == '}'
                sc.pos = nextind(sc.s, sc.pos)
                return obj
            elseif sep == ','
                sc.pos = nextind(sc.s, sc.pos)
            else
                throw(CertRejectError("expected ',' or '}' in JSON object"))
            end
        end
    elseif c == '['
        sc.pos = nextind(sc.s, sc.pos)
        arr = Any[]
        skip_ws!(sc)
        if sc.pos <= sc.len && sc.s[sc.pos] == ']'
            sc.pos = nextind(sc.s, sc.pos)
            return arr
        end
        while true
            push!(arr, parse_json_value!(sc))
            skip_ws!(sc)
            req(sc.pos <= sc.len, "unterminated JSON array")
            sep = sc.s[sc.pos]
            if sep == ']'
                sc.pos = nextind(sc.s, sc.pos)
                return arr
            elseif sep == ','
                sc.pos = nextind(sc.s, sc.pos)
            else
                throw(CertRejectError("expected ',' or ']' in JSON array"))
            end
        end
    elseif c == '"'
        return parse_json_string!(sc)
    elseif c == '-' || ('0' <= c <= '9')
        return parse_json_int!(sc)
    elseif startswith(SubString(sc.s, sc.pos), "true")
        sc.pos = nextind(sc.s, sc.pos, 4)
        return true
    elseif startswith(SubString(sc.s, sc.pos), "false")
        sc.pos = nextind(sc.s, sc.pos, 5)
        return false
    elseif startswith(SubString(sc.s, sc.pos), "null")
        sc.pos = nextind(sc.s, sc.pos, 4)
        return nothing
    else
        throw(CertRejectError("invalid JSON token (possibly NaN/Infinity)"))
    end
end

function parse_strict_json(raw::String)::Any
    sc = JsonScanner(raw, firstindex(raw), lastindex(raw))
    val = parse_json_value!(sc)
    skip_ws!(sc)
    req(sc.pos > sc.len, "trailing data after JSON root")
    return val
end

function parse_exact_bigint(v::Any, name::String; lo::BigInt = big(-10)^30, hi::BigInt = big(10)^30)::BigInt
    req(!(v isa Bool) && v isa BigInt, name * " must be exact integer")
    req(lo <= v <= hi, name * " out of allowed integer range")
    return v
end

function parse_exact_int(v::Any, name::String; lo::Int = 0, hi::Int = 1000000)::Int
    req(!(v isa Bool) && v isa BigInt, name * " must be exact integer")
    req(BigInt(lo) <= v <= BigInt(hi), name * " out of Int bounds")
    return Int(v)
end

function parse_ascii_bigint(tok::AbstractString, name::String)::BigInt
    req(length(tok) > 0, name * " empty integer token")
    idx = firstindex(tok)
    if tok[idx] == '-'
        idx = nextind(tok, idx)
        req(idx <= lastindex(tok), name * " bare minus sign")
    end
    while idx <= lastindex(tok)
        ch = tok[idx]
        req('0' <= ch <= '9', name * " non-digit in exact rational")
        idx = nextind(tok, idx)
    end
    return parse(BigInt, tok)
end

function parse_exact_rat(v::Any, name::String)::Rational{BigInt}
    req(v isa String, name * " must be exact rational string")
    req(length(v) > 0 && !occursin('.', v) && !occursin('e', v) && !occursin('E', v) && !occursin(' ', v),
        name * " forbidden float/whitespace in rational")
    parts = split(v, '/')
    if length(parts) == 1
        num = parse_ascii_bigint(parts[1], name)
        req(num == 0 || ndigits(abs(num); base=2) <= 512, name * " numerator exceeds 512-bit safety limit")
        return num // big(1)
    elseif length(parts) == 2
        num = parse_ascii_bigint(parts[1], name)
        den = parse_ascii_bigint(parts[2], name)
        req(den > 0, name * " denominator must be > 0")
        req((num == 0 || ndigits(abs(num); base=2) <= 512) && ndigits(den; base=2) <= 512,
            name * " integer component exceeds 512-bit safety limit")
        return num // den
    else
        throw(CertRejectError(name * " invalid rational syntax"))
    end
end

# ---------------------------------------------------------------------------
# Pure Exact Rational Interval Arithmetic (Zero BigFloat, Zero Floats)
# ---------------------------------------------------------------------------
const Q = Rational{BigInt}
const IV = Tuple{Q, Q}

@inline function quant_lo(x::Q, D::BigInt)::Q
    return fld(numerator(x) * D, denominator(x)) // D
end

@inline function quant_hi(x::Q, D::BigInt)::Q
    return cld(numerator(x) * D, denominator(x)) // D
end

@inline function iv_add(a::IV, b::IV)::IV
    return (a[1] + b[1], a[2] + b[2])
end

function isqrt_ceil_big(n::BigInt)::BigInt
    req(n >= 0, "isqrt_ceil_big requires n >= 0")
    r = isqrt(n)
    return (r * r == n) ? r : (r + big(1))
end

function sqrt_iv(x::Q, D::BigInt)::IV
    req(x >= 0, "sqrt_iv requires x >= 0")
    if x == 0
        return (Q(0), Q(0))
    end
    D2 = D * D
    n_lo = fld(numerator(x) * D2, denominator(x))
    n_hi = cld(numerator(x) * D2, denominator(x))
    return (isqrt(n_lo) // D, isqrt_ceil_big(n_hi) // D)
end

function nth_root_iv(x::Q, q::Int, D::BigInt)::IV
    req(x > 0 && q >= 1, "nth_root_iv invalid arguments")
    if q == 1
        return (x, x)
    end
    if q == 2
        return sqrt_iv(x, D)
    end
    Dq = D^q
    num_t = numerator(x) * Dq
    den_t = denominator(x)
    # Binary search m_lo = max m with m^q * den_t <= num_t
    hi = big(1)
    while (hi^q) * den_t <= num_t
        hi <<= 1
    end
    lo = hi >> 1
    while lo < hi
        mid = (lo + hi + big(1)) >> 1
        if (mid^q) * den_t <= num_t
            lo = mid
        else
            hi = mid - big(1)
        end
    end
    m_lo = lo
    m_hi = ((m_lo^q) * den_t == num_t) ? m_lo : (m_lo + big(1))
    return (m_lo // D, m_hi // D)
end

function rpow_iv(x::Q, p::Int, q::Int, D::BigInt)::IV
    req(x > 0 && q >= 1, "rpow_iv invalid arguments")
    if p == 0
        return (Q(1), Q(1))
    end
    if p < 0
        lo, hi = rpow_iv(x, -p, q, D)
        return (quant_lo(inv(hi), D), quant_hi(inv(lo), D))
    end
    return nth_root_iv(x^p, q, D)
end

function log_unit_iv(m::Q, n_terms::Int, D::BigInt)::IV
    req(Q(1) <= m <= Q(2), "log_unit_iv domain error")
    if m == 1
        return (Q(0), Q(0))
    end
    y = (m - Q(1)) // (m + Q(1))
    y2 = y * y
    s_lo = Q(0)
    s_hi = Q(0)
    p_lo = y
    p_hi = y
    D2 = D * big(10000)
    for k in 0:(n_terms - 1)
        denom = big(2 * k + 1)
        s_lo += quant_lo(p_lo // denom, D2)
        s_hi += quant_hi(p_hi // denom, D2)
        p_lo = quant_lo(p_lo * y2, D2)
        p_hi = quant_hi(p_hi * y2, D2)
    end
    rem_hi = quant_hi(p_hi // (big(2 * n_terms + 1) * (Q(1) - y2)), D2)
    return (quant_lo(big(2) * s_lo, D), quant_hi(big(2) * (s_hi + rem_hi), D))
end

function log_iv(x::Q, D::BigInt)::IV
    req(x > 0, "log_iv domain error")
    k = 0
    m = x
    while m >= Q(2)
        m //= big(2)
        k += 1
    end
    while m < Q(1)
        m *= big(2)
        k -= 1
    end
    D_in = D * big(100)
    lm_lo, lm_hi = log_unit_iv(m, 34, D_in)
    if k == 0
        return (quant_lo(lm_lo, D), quant_hi(lm_hi, D))
    end
    l2_lo, l2_hi = log_unit_iv(Q(2), 38, D_in)
    if k > 0
        return (quant_lo(lm_lo + big(k) * l2_lo, D), quant_hi(lm_hi + big(k) * l2_hi, D))
    else
        return (quant_lo(lm_lo + big(k) * l2_hi, D), quant_hi(lm_hi + big(k) * l2_lo, D))
    end
end

function exp_small_iv(y::Q, n_terms::Int, D::BigInt)::IV
    req(abs(y) <= Q(1) // big(2), "exp_small_iv domain error")
    s = Q(1)
    term = Q(1)
    for k in 1:n_terms
        term = term * y // big(k)
        s += term
    end
    rem = (abs(y)^(n_terms + 1)) * big(2) // factorial(big(n_terms + 1))
    return (quant_lo(s - rem, D), quant_hi(s + rem, D))
end

function exp_iv(x::Q, D::BigInt)::IV
    if x == 0
        return (Q(1), Q(1))
    end
    ax = abs(x)
    k = 0
    scale = big(1)
    while ax > scale // big(2)
        k += 1
        scale <<= 1
    end
    D_in = D * (big(10)^(k + 6))
    lo, hi = exp_small_iv(x // scale, 28, D_in)
    req(lo > 0, "exp_small_iv nonpositive lower bound")
    for _ in 1:k
        lo = quant_lo(lo * lo, D_in)
        hi = quant_hi(hi * hi, D_in)
    end
    return (quant_lo(lo, D), quant_hi(hi, D))
end

function atan_inv_iv(m::Int, n_terms::Int)::IV
    s = Q(0)
    m_big = big(m)
    m2 = m_big * m_big
    pm = m_big
    for k in 0:(n_terms - 1)
        term = Q(1) // (big(2 * k + 1) * pm)
        s = iseven(k) ? (s + term) : (s - term)
        pm *= m2
    end
    nxt = Q(1) // (big(2 * n_terms + 1) * pm)
    return iseven(n_terms) ? (s, s + nxt) : (s - nxt, s)
end

function pi_iv(D::BigInt)::IV
    a5_lo, a5_hi = atan_inv_iv(5, 22)
    a239_lo, a239_hi = atan_inv_iv(239, 10)
    return (quant_lo(big(4) * (big(4) * a5_lo - a239_hi), D),
            quant_hi(big(4) * (big(4) * a5_hi - a239_lo), D))
end

# ---------------------------------------------------------------------------
# Number-Theoretic Helpers
# ---------------------------------------------------------------------------
function sieve_primes(limit::Int)::Vector{Int}
    limit < 2 && return Int[]
    is_p = fill(true, limit)
    is_p[1] = false
    p = 2
    while p * p <= limit
        if is_p[p]
            for m in (p * p):p:limit
                is_p[m] = false
            end
        end
        p += 1
    end
    return [i for i in 2:limit if is_p[i]]
end

function verify_mod210_discrepancy(claimed::Dict{String, Any})::Tuple{Q, Q, Q, Q}
    D = big(8) // big(35)
    U_prev = 0
    m_max = Q(0)
    m_min = Q(0)
    for n in 1:210
        left_val = big(U_prev) // big(1) - D * big(n)
        if left_val < m_min
            m_min = left_val
        end
        if gcd(n, 210) == 1
            U_prev += 1
        end
        right_val = big(U_prev) // big(1) - D * big(n)
        if right_val > m_max
            m_max = right_val
        end
    end
    req(U_prev == 48, "phi(210) must equal 48")
    span = m_max - m_min

    req(parse_exact_rat(get(claimed, "density_D", nothing), "density_D") == D, "density_D mismatch")
    req(parse_exact_rat(get(claimed, "M_max", nothing), "M_max") == m_max, "M_max mismatch")
    req(parse_exact_rat(get(claimed, "M_min", nothing), "M_min") == m_min, "M_min mismatch")
    req(parse_exact_rat(get(claimed, "span_J0", nothing), "span_J0") == span, "span_J0 mismatch")
    return (D, m_max, m_min, span)
end

function verify_E_bounds(
    C_quad::Q, C_pow::Q, x_lo::Q, x_hi::Q, n_panels::Int, trunc_M::Int, A_iv::IV, D::Q
)
    # 1) Divisor sums of 105
    pos_sum = 0
    neg_sum = 0
    for j in 1:105
        if 105 % j == 0
            cnt = (j % 3 == 0 ? 1 : 0) + (j % 5 == 0 ? 1 : 0) + (j % 7 == 0 ? 1 : 0)
            if iseven(cnt)
                pos_sum += j
            else
                neg_sum += j
            end
        end
    end
    req(pos_sum == 72 && neg_sum == 120, "divisor sum of 105 failed")
    req(C_quad >= big(max(pos_sum, neg_sum)) // big(24), "C_E_quad < 5")

    # 2) (0, x_lo]
    req(x_lo > 0 && x_hi > x_lo, "invalid E split points")
    req(((C_quad // C_pow)^5) * (x_lo^8) <= Q(1), "C_quad*x^2 <= C_pow*x^(2/5) failed on (0, x_lo]")

    # 3) [x_lo, x_hi] monotone interval sweep
    cop_ns = [n for n in 1:trunc_M if gcd(n, 210) == 1]
    req(!isempty(cop_ns) && cop_ns[1] == 1, "coprime list error")
    next_n = trunc_M + 1
    while gcd(next_n, 210) != 1
        next_n += 1
    end

    n1 = div(n_panels, 2)
    n2 = n_panels - n1
    mid = Q(1)
    req(x_lo < mid < x_hi, "E split requires x_lo < 1 < x_hi")
    knots = Q[]
    for i in 0:(n1 - 1)
        push!(knots, x_lo + (mid - x_lo) * big(i) // big(n1))
    end
    for i in 0:n2
        push!(knots, mid + (x_hi - mid) * big(i) // big(n2))
    end

    D18 = big(10)^18
    D20 = big(10)^20
    exp_neg_k = [exp_iv(-xk, D18) for xk in knots]
    log_k = [log_iv(xk, D18) for xk in knots]

    head_vals = IV[]
    for (elo, ehi) in exp_neg_k
        s_lo = elo
        s_hi = ehi
        p_lo = elo
        p_hi = ehi
        prev_n = 1
        e2_lo = quant_lo(elo * elo, D18)
        e2_hi = quant_hi(ehi * ehi, D18)
        for idx_c in 2:length(cop_ns)
            n = cop_ns[idx_c]
            steps = div(n - prev_n, 2)
            for _ in 1:steps
                p_lo = quant_lo(p_lo * e2_lo, D18)
                p_hi = quant_hi(p_hi * e2_hi, D18)
            end
            s_lo += quant_lo(p_lo // big(n), D18)
            s_hi += quant_hi(p_hi // big(n), D18)
            prev_n = n
        end
        push!(head_vals, (s_lo, s_hi))
    end

    for idx in 1:(length(knots) - 1)
        a = knots[idx]
        sm_lo = head_vals[idx + 1][1]
        sm_hi = head_vals[idx][2]
        e_na_hi = exp_iv(-big(next_n) * a, D18)[2]
        e_2a_hi = exp_iv(-big(2) * a, D18)[2]
        req(e_2a_hi < Q(1), "1 - e^(-2a) <= 0")
        tail_hi = e_na_hi // (big(next_n) * (Q(1) - e_2a_hi))

        E_lo = sm_lo + D * (log_k[idx][1] - A_iv[2])
        E_hi = sm_hi + tail_hi + D * (log_k[idx + 1][2] - A_iv[1])
        bound_mag = max(abs(E_lo), abs(E_hi))
        if bound_mag > 0
            req(((bound_mag // C_pow)^5) <= a * a, "E(x) bound failed on panel")
        end
    end

    # 4) [x_hi, inf)
    req(x_hi >= Q(1), "x_hi must be >= 1")
    e_xhi_lo, e_xhi_hi = exp_iv(-x_hi, D20)
    req(x_hi * e_xhi_hi < D, "r'(x) <= 0 at x_hi")
    log_xhi_lo = log_iv(x_hi, D20)[1]
    r_xhi_lo = e_xhi_lo + D * (log_xhi_lo - A_iv[2])
    if r_xhi_lo < 0
        req((((-r_xhi_lo) // C_pow)^5) <= x_hi * x_hi, "E lower bound failed at x_hi")
    end
    e_11_hi = exp_iv(-big(11) * x_hi, D20)[2]
    e_2_hi = exp_iv(-big(2) * x_hi, D20)[2]
    t1_hi = e_xhi_hi + e_11_hi // (big(11) * (Q(1) - e_2_hi))
    xhi_p04_lo = rpow_iv(x_hi, 2, 5, D20)[1]
    e_inv_hi = exp_iv(Q(-1), D20)[2]
    e_2A5_hi = exp_iv((-big(2) // big(5)) * A_iv[1], D20)[2]
    inf_ub = t1_hi // xhi_p04_lo + (big(5) // big(2)) * D * e_inv_hi * e_2A5_hi
    req(inf_ub <= C_pow, "|E(x)| upper bound on [x_hi, inf) failed")
    return nothing
end

function verify_c_err_bounds(
    K_cut::Int, P0::Int, Nz::Int, C_quad::Q, C_pow::Q, b_lo::Q, z0_lo::Q
)::Tuple{Q, Q, Q}
    primes_all = sieve_primes(max(K_cut, P0))
    primes_gt7 = [p for p in primes_all if p > 7]

    small_c = Dict{Int, Q}(1 => Q(1))
    for p in primes_gt7
        p > K_cut && break
        cp1 = big(2) // (big(p) * big(p - 2))
        cp2 = big(-1) // (big(p) * big(p - 2))
        new_items = Dict{Int, Q}()
        for (k, ck) in small_c
            kp = big(k) * big(p)
            if kp <= big(K_cut)
                new_items[Int(kp)] = ck * cp1
            end
            kpp = kp * big(p)
            if kpp <= big(K_cut)
                new_items[Int(kpp)] = ck * cp2
            end
        end
        for (nk, nv) in new_items
            small_c[nk] = nv
        end
    end

    D16 = big(10)^16
    D18 = big(10)^18
    sum_k2 = Q(0)
    sum_k04_lo = Q(0)
    for (k, ck) in small_c
        ac = abs(ck)
        kb = big(k)
        sum_k2 += ac * (kb * kb)
        if k == 1
            sum_k04_lo += ac
        else
            k04_lo = rpow_iv(kb // big(1), 2, 5, D16)[1]
            sum_k04_lo += quant_lo(ac * k04_lo, D18)
        end
    end

    head_hi = Q(1)
    for p in primes_gt7
        p > P0 && break
        pb = big(p)
        p04_hi = rpow_iv(pb // big(1), 2, 5, D16)[2]
        p08_hi = quant_hi(p04_hi * p04_hi, D16)
        fac = Q(1) + (big(2) * p04_hi + p08_hi) // (pb * big(p - 2))
        head_hi = quant_hi(head_hi * fac, D18)
    end

    function P_tail_hi(p_num::Int, q_den::Int)::Q
        z_hi = Q(1)
        for n in 2:Nz
            z_hi += rpow_iv(big(n) // big(1), -p_num, q_den, D16)[2]
        end
        tail_pow_hi = rpow_iv(big(2 * Nz + 1) // big(2), q_den - p_num, q_den, D16)[2]
        z_hi += tail_pow_hi // (big(p_num - q_den) // big(q_den))
        ep_hi = Q(1)
        for p in primes_all
            p > P0 && break
            p_neg_lo = rpow_iv(big(p) // big(1), -p_num, q_den, D16)[1]
            ep_hi = quant_hi(ep_hi * (Q(1) - p_neg_lo), D18)
        end
        prod_hi = quant_hi(z_hi * ep_hi, D18)
        req(prod_hi >= Q(1), "Euler product P_tail argument < 1")
        return log_iv(prod_hi, D18)[2]
    end

    pt12_hi = P_tail_hi(6, 5)
    pt16_hi = P_tail_hi(8, 5)
    exp_arg_hi = (big(P0) // big(P0 - 2)) * (pt12_hi + big(2) * pt16_hi)
    tot_sum_hi = quant_hi(head_hi * exp_iv(exp_arg_hi, D18)[2], D18)
    rem_sum_hi = tot_sum_hi - sum_k04_lo
    req(rem_sum_hi > 0, "subtracted remainder sum nonpositive")

    z0_85_lo = rpow_iv(z0_lo, 8, 5, D18)[1]
    z0h_85_lo = rpow_iv(z0_lo // big(2), 8, 5, D18)[1]
    c_err_z0 = quant_hi((C_quad * sum_k2 // z0_85_lo + C_pow * rem_sum_hi) // b_lo, D16)
    c_err_z0h = quant_hi((C_quad * sum_k2 // z0h_85_lo + C_pow * rem_sum_hi) // b_lo, D16)
    return (tot_sum_hi, c_err_z0, c_err_z0h)
end

# Exact Bivariate Polynomial over Q
const Poly = Dict{Tuple{Int, Int}, Q}

function p_add(A::Poly, B::Poly)::Poly
    R = copy(A)
    for (k, v) in B
        nv = get(R, k, Q(0)) + v
        if nv == 0
            delete!(R, k)
        else
            R[k] = nv
        end
    end
    return R
end

function p_mul(A::Poly, B::Poly)::Poly
    R = Poly()
    for ((i, j), v) in A
        for ((k, l), w) in B
            key = (i + k, j + l)
            R[key] = get(R, key, Q(0)) + v * w
        end
    end
    for k in collect(keys(R))
        if R[k] == 0
            delete!(R, k)
        end
    end
    return R
end

function p_scale(A::Poly, s::Q)::Poly
    s == 0 && return Poly()
    R = Poly()
    for (k, v) in A
        R[k] = v * s
    end
    return R
end

function verify_certificate(cert::Any)::Dict{String, Any}
    req(cert isa Dict{String, Any}, "certificate root must be a JSON object")
    req(get(cert, "schema_version", nothing) == "hunter_eta_c81a_ub_v1", "schema_version mismatch")
    req(get(cert, "constant_id", nothing) == "C_81a", "constant_id mismatch")
    req(get(cert, "side", nothing) == "upper_bound", "side mismatch")

    claimed_ub = parse_exact_rat(get(cert, "claimed_upper_bound", nothing), "claimed_upper_bound")
    req(claimed_ub > 0, "claimed_upper_bound must be > 0")

    up = get(cert, "upstream_inputs", nothing)
    ap = get(cert, "analytic_parameters", nothing)
    dm = get(cert, "discrepancy_mod210_claimed", nothing)
    req(up isa Dict{String, Any} && ap isa Dict{String, Any} && dm isa Dict{String, Any}, "missing sections")

    W_wheel = parse_exact_int(get(up, "wheel_W", nothing), "wheel_W"; lo=105, hi=105)
    mod_wheel = parse_exact_int(get(up, "wheel_modulus", nothing), "wheel_modulus"; lo=210, hi=210)
    req(mod_wheel == 2 * W_wheel, "modulus != 2*W")
    V = parse_exact_rat(get(up, "V", nothing), "V")
    h = parse_exact_rat(get(up, "h", nothing), "h")
    L = parse_exact_rat(get(up, "L", nothing), "L")
    Y_cut = parse_exact_bigint(get(up, "Y_prefix_cutoff_int", nothing), "Y_prefix_cutoff_int";
                               lo=big(10)^19, hi=big(10)^19)
    B_rem = parse_exact_rat(get(up, "B_rem_upper", nothing), "B_rem_upper")
    C_lo = parse_exact_rat(get(up, "twin_prime_C_lower", nothing), "twin_prime_C_lower")
    C_hi = parse_exact_rat(get(up, "twin_prime_C_upper", nothing), "twin_prime_C_upper")

    req(V == big(43399) // big(1000) && h == big(35) // big(100) && L == V + h, "V, h, L mismatch")
    req(B_rem == parse(BigInt, "184158884967281558953693") // (big(10)^23), "B_rem mismatch")
    req(C_lo == big(1320323) // big(1000000) && C_hi == big(1320324) // big(1000000), "C bounds mismatch")

    D18 = big(10)^18
    D20 = big(10)^20
    D22 = big(10)^22
    D24 = big(10)^24
    D28 = big(10)^28

    logY_lo = log_iv(Y_cut // big(1), D20)[1]
    req(L < logY_lo, "L must be < log(Y)")
    ln2_lo, ln2_hi = log_unit_iv(Q(2), 40, D24)
    req(h < ln2_lo, "h must be < log(2)")

    t = parse_exact_rat(get(ap, "t", nothing), "t")
    a = parse_exact_rat(get(ap, "a", nothing), "a")
    B0 = parse_exact_rat(get(ap, "B0", nothing), "B0")
    c_shift = parse_exact_rat(get(ap, "c_shift", nothing), "c_shift")
    w0_psi = parse_exact_rat(get(ap, "w0_psi", nothing), "w0_psi")
    K_dig_c = parse_exact_int(get(ap, "K_digamma_complex", nothing), "K_digamma_complex"; lo=1, hi=20)
    K_dig_r = parse_exact_int(get(ap, "K_digamma_real", nothing), "K_digamma_real"; lo=3, hi=40)
    C_E_quad = parse_exact_rat(get(ap, "C_E_quad", nothing), "C_E_quad")
    C_E_pow = parse_exact_rat(get(ap, "C_E_pow", nothing), "C_E_pow")
    E_lo_pt = parse_exact_rat(get(ap, "E_split_lo", nothing), "E_split_lo")
    E_hi_pt = parse_exact_rat(get(ap, "E_split_hi", nothing), "E_split_hi")
    E_panels = parse_exact_int(get(ap, "E_grid_panels", nothing), "E_grid_panels"; lo=40, hi=600)
    E_trunc = parse_exact_int(get(ap, "E_trunc_M", nothing), "E_trunc_M"; lo=40, hi=400)
    K_cut = parse_exact_int(get(ap, "K_cut_small_k", nothing), "K_cut_small_k"; lo=1, hi=2000)
    P0 = parse_exact_int(get(ap, "P0_euler_head", nothing), "P0_euler_head"; lo=50, hi=2000)
    Nz = parse_exact_int(get(ap, "Nz_zeta_tail", nothing), "Nz_zeta_tail"; lo=50, hi=2000)
    tail_eps = parse_exact_rat(get(ap, "tail_negligible_eps", nothing), "tail_negligible_eps")
    b0_ub = parse_exact_rat(get(ap, "b0_gamma_third_upper", nothing), "b0_gamma_third_upper")
    z210_ub = parse_exact_rat(get(ap, "zeta210_four_thirds_upper", nothing), "zeta210_four_thirds_upper")
    eq22_c = parse_exact_rat(get(ap, "eq22_const_upper", nothing), "eq22_const_upper")

    req(Q(0) < t <= (big(1) // big(4)), "t out of valid range (0, 1/4]")
    req((big(1) // big(2)) < a < Q(1), "a must lie in (1/2, 1)")
    req(Q(0) < B0 < Q(1), "B0 must lie in (0, 1)")
    req(w0_psi > 0, "w0_psi must be > 0")
    req(tail_eps > 0, "tail_eps must be > 0")

    delta = big(5) // big(16)
    D, M_max, M_min, span = verify_mod210_discrepancy(dm)
    b_lo = delta // C_hi
    F0_hi = big(16) // (b_lo * b_lo)

    A_iv = (Q(0), Q(0))
    for p in (2, 3, 5, 7)
        lp = log_iv(big(p) // big(1), D24)
        A_iv = iv_add(A_iv, (lp[1] // big(p - 1), lp[2] // big(p - 1)))
    end

    # Step 1: |E(x)| bounds for all x > 0
    verify_E_bounds(C_E_quad, C_E_pow, E_lo_pt, E_hi_pt, E_panels, E_trunc, A_iv, D)

    # Step 2: z0 and c_err
    expV4_lo, expV4_hi = exp_iv(V // big(4), D20)
    z0_lo = quant_lo(t * expV4_lo, D18)
    z0_hi = quant_hi(t * expV4_hi, D18)
    req(z0_lo > big(6440), "z0_lo must exceed 6440")

    tot_c_sum_hi, c_err_z0, c_err_z0h = verify_c_err_bounds(K_cut, P0, Nz, C_E_quad, C_E_pow, b_lo, z0_lo)

    # Step 3: eta, c_shift, cubic inequality, tail bound, eps
    lt_lo, lt_hi = log_iv(t, D24)
    eta_lo = big(4) * (A_iv[1] + lt_lo)
    eta_hi = big(4) * (A_iv[2] + lt_hi)
    U = V + c_shift
    req(U > big(12), "U must exceed 12")
    req(big(2) * eta_lo - big(3) * c_shift > 0, "2*eta - 3*c <= 0")
    req(big(2) * (big(2) * eta_lo - big(3) * c_shift) * V + (eta_lo * eta_lo - big(3) * c_shift * c_shift) > 0, "P'(V) <= 0")
    req(V * (V + eta_lo) * (V + eta_lo) >= U * U * U, "V*(V+eta)^2 < (V+c)^3")

    exp3V4_lo = quant_lo(expV4_lo * expV4_lo * expV4_lo, big(10)^12)
    req((big(3) // big(4)) * exp3V4_lo // t > (big(7) // big(20)), "tail monotonicity failed")
    ratio_min = exp3V4_lo // t - big(2) // z0_lo
    req(ratio_min > big(1000), "ratio_min <= 1000")
    e_m500_hi = exp_iv(Q(-500), D24)[2]
    req(big(2) * (Q(1) + z0_hi) * e_m500_hi <= tail_eps * b_lo, "negligible tail bound failed")

    z0_m04_hi = rpow_iv(z0_lo, -2, 5, D20)[2]
    z0h_m04_hi = rpow_iv(z0_lo // big(2), -2, 5, D20)[2]
    err_G = quant_hi(c_err_z0 * z0_m04_hi, D18)
    err_G2 = quant_hi(big(4) * c_err_z0h * z0h_m04_hi, D18)
    denom_eps = Q(1) - big(4) * (err_G + tail_eps) // (V + eta_lo)
    req(denom_eps > 0, "denom_eps <= 0")
    eps = quant_hi(inv(denom_eps * denom_eps) - Q(1), D18)

    shift_G_lo = quant_lo(c_shift + big(4) * ln2_lo - eta_hi, D18)
    req(shift_G_lo >= 0, "shift_G_lo must be >= 0 for valid pole_ub eps*I2 upper bound")
    req(U > big(2) * shift_G_lo, "U > 2*shift_G_lo failed")

    # Step 4: Main / Pole term P_0 with exact Jensen ramp lower bound
    s0 = big(10) // U
    I2 = (big(10) // (U * U)) * (inv(Q(1) + big(2) * s0) + (big(2) * s0 * s0) // ((Q(1) + big(2) * s0)^2))
    I3 = (big(10) // (U * U * U)) * (inv(Q(1) + big(3) * s0) + (big(3) * s0 * s0) // ((Q(1) + big(3) * s0)^2))
    U_j = U + (big(3) // big(10)) * h
    ramp_save_lo = (h // big(2)) * (U_j - shift_G_lo) // (U_j * U_j * U_j)
    req(ramp_save_lo > 0, "ramp_save_lo <= 0")
    pole_ub = quant_hi(
        big(8) * C_hi * (inv(U) - shift_G_lo // (big(2) * U * U) - ramp_save_lo + eps * I2 + err_G2 * (Q(1) + eps) * I3),
        D20,
    )

    # Step 5: First factor A
    M_lo = quant_lo(B0 * z0_lo, D18)
    M_hi = quant_hi(B0 * z0_hi, D18)
    l0_lo = quant_lo(c_shift + big(4) * log_iv(M_lo // (big(2) * t), D22)[1], D18)
    l0_hi = quant_hi(c_shift + big(4) * log_iv(M_hi // (big(2) * t), D22)[2], D18)
    req(l0_lo > big(8), "l0_lo <= 8")

    z_psi = (big(1) // big(4)) + a // big(2)
    psi_real_hi = log_iv(z_psi + big(K_dig_r), D22)[2] - inv(big(2) * (z_psi + big(K_dig_r)))
    for j in 0:(K_dig_r - 1)
        psi_real_hi -= inv(z_psi + big(j))
    end
    psi_real_hi = quant_hi(psi_real_hi, D18)

    log105_hi = log_iv(Q(105), D22)[2]
    log3_hi = log_iv(Q(3), D22)[2]
    eq8_c_hi = quant_hi(log105_hi // big(2) + log3_hi // big(15), D18)
    pi_lo, pi_hi = pi_iv(D24)
    logpi_lo = log_iv(pi_lo, D22)[1]

    k0_lo = quant_lo(c_shift // big(2) - big(2) * lt_hi - eq8_c_hi + logpi_lo - psi_real_hi, D18)
    req(l0_lo > big(3) * k0_lo && k0_lo > 0, "l0 > 3*k0 > 0 failed")
    t1_A = inv(big(8) * l0_lo) - k0_lo // (big(8) * l0_lo * l0_lo)
    t2_A = (Q(1) - big(2) * k0_lo // l0_lo) // (big(2) * (l0_hi + big(4)) * (l0_hi + big(4)))
    req(t2_A > 0, "t2_A <= 0")
    bnd_A = (big(2) * M_max * D // M_lo + (M_max * M_max) // (M_lo * M_lo)) *
            ((big(1) // big(2)) - k0_lo // l0_hi) // (l0_lo * l0_lo)
    sig = (big(1) // big(2)) + a
    diag_c = (inv(sig) + inv(sig - Q(1))) // big(2)
    diag_A = (D // (big(2) * M_lo) + M_max // (M_lo * M_lo)) * diag_c // (l0_lo^3)
    first_ub = quant_hi((D * D * (t1_A - t2_A) + bnd_A + diag_A) // (big(2) * a), D22)
    req(first_ub > 0, "first_ub <= 0")

    # Step 6: Concave digamma tangent (Eq. 15)
    rK = big(4 * K_dig_c + 1) // big(4)
    rK2 = rK * rK
    gpw_exact = inv(big(2) * (rK2 + w0_psi)) + (rK // big(2)) // ((rK2 + w0_psi)^2)
    gw_rat = inv(big(12) * rK2) - (rK // big(2)) // (rK2 + w0_psi)
    for j in 0:(K_dig_c - 1)
        rj = big(4 * j + 1) // big(4)
        rj2 = rj * rj
        gpw_exact += rj // ((rj2 + w0_psi)^2)
        gw_rat -= rj // (rj2 + w0_psi)
    end
    log_rK2w0_hi = log_iv(rK2 + w0_psi, D22)[2]
    gw_hi = log_rK2w0_hi // big(2) + gw_rat
    c_psi0_hi = quant_hi(gw_hi - w0_psi * gpw_exact, D18)
    c_psi2_exact = quant_hi(gpw_exact // big(4), D18)
    eq16_c_hi = quant_hi(eq8_c_hi - logpi_lo + c_psi0_hi, D18)

    # Step 7: Second factor B = J1 + ... + J6
    ah = a - (big(1) // big(2))
    rho_min = -big(3) // U - eps // big(10)
    req(ah + rho_min > 0, "H_m positivity failed")
    rho_p_max = big(3) // (U * U) + eps // big(100)
    q_shift_lo = quant_lo(big(2) + c_shift // big(2) - big(2) * lt_hi - eq16_c_hi, D18)
    req(q_shift_lo >= 0, "q_shift_lo must be >= 0 for valid J2/J3 upper bounds")
    req((big(1) // big(2)) - q_shift_lo // U > 0, "Q positivity failed")
    req((big(1) // big(2)) - q_shift_lo // (U + h) > 0, "Qr positivity failed")
    req(Q(1) - big(6) * (big(2) - B0) // (U + h) > 0, "Pr positivity failed")
    req(ah - big(3) // U > 0, "H - 3/U positivity failed")

    function moment_val(poly::Poly)::Q
        tot = Q(0)
        for ((i, j), cf) in poly
            m_x = factorial(big(i + 1)) // (big(1) << (i + 2))
            if j == 0
                tot += cf * m_x
            else
                req(j >= 2, "moment_val requires j==0 or j>=2")
                tot += cf * m_x // (big(j - 1) * (U^(j - 1)))
            end
        end
        return tot
    end

    x_p = Poly((1, 0) => Q(1))
    y_p = Poly((0, 1) => Q(1))
    ONE_p = Poly((0, 0) => Q(1))

    P_p = p_mul(p_mul(x_p, x_p), p_add(ONE_p, p_mul(p_add(p_scale(x_p, Q(6)), Poly((0, 0) => Q(-12))), y_p)))
    xB = p_add(x_p, Poly((0, 0) => B0))
    xB2 = p_mul(xB, xB)
    Pd_p = p_add(
        p_mul(p_add(xB2, p_scale(p_mul(x_p, x_p), Q(-1))), p_add(ONE_p, p_scale(x_p, big(6) // U))),
        p_scale(xB2, big(6) * B0 // U),
    )
    Pr_p = p_mul(xB2, p_add(Poly((0, 0) => Q(1) - big(6) * (big(2) - B0) // (U + h)), p_scale(x_p, big(6) // U)))
    Pmax_p = p_mul(xB2, p_add(ONE_p, p_scale(x_p, big(6) // U)))
    G_poly = p_add(Poly((0, 0) => big(1) // big(2)), p_mul(p_add(x_p, Poly((0, 0) => -q_shift_lo)), y_p))
    Gr_p = p_add(Poly((0, 0) => (big(1) // big(2)) - q_shift_lo // (U + h)), p_scale(x_p, inv(U)))
    H_poly = p_add(Poly((0, 0) => ah), p_scale(x_p, big(1) // big(4)))

    req((big(1) // big(2)) - ah > 0, "quadratic vertex check for j0")
    j0 = max(abs(-ah // big(2)) + rho_p_max, abs((-(big(1) // big(2)) + rho_min) * (ah + rho_min)) + rho_p_max)
    j1 = max(abs(ah // big(4) - big(3) // big(16)), abs(ah // big(4) - big(3) // big(16) + rho_min // big(2)))
    J_poly = p_add(p_add(Poly((0, 0) => j0), p_scale(x_p, j1)), p_scale(p_mul(x_p, x_p), big(1) // big(16)))

    unimodal_fac = (Q(1) + big(2) * span // (D * z0_lo))^2
    K0 = quant_hi(D * D * (t^4) * ((Q(1) + eps)^2) * unimodal_fac, D22)

    Hmy = p_add(H_poly, p_scale(y_p, Q(-3)))
    J1_poly = p_mul(p_mul(y_p, y_p), p_mul(P_p, p_mul(G_poly, p_mul(Hmy, Hmy))))
    J1 = quant_hi(K0 * moment_val(J1_poly), D24)

    J2_poly = p_mul(Pd_p, p_mul(p_add(Poly((0, 0) => big(1) // big(2)), p_scale(x_p, inv(U))), p_mul(H_poly, H_poly)))
    J2 = quant_hi(K0 * (big(4) // (U * U)) * moment_val(J2_poly), D24)

    r_shift = max(Q(0), ah - big(3) // (U + h))
    J3_poly = p_mul(Pr_p, p_mul(Gr_p, p_add(Poly((0, 0) => (big(6) // big(5)) // h + r_shift), p_scale(x_p, big(1) // big(4)))))
    J3 = quant_hi(K0 * inv(U * U) * moment_val(J3_poly), D24)

    rp_c = max(abs(a - Q(1)), abs(a - Q(1) + big(2) * rho_min))
    rp_poly = p_add(Poly((0, 0) => rp_c), p_scale(x_p, big(1) // big(2)))
    arch_inner = p_add(
        p_scale(p_add(Poly((0, 0) => big(24) // (h^3)), p_scale(p_mul(rp_poly, rp_poly), (big(24) // big(5)) // h)), inv(U^3)),
        p_scale(p_mul(J_poly, J_poly), big(2) // (U * U)),
    )
    J4 = quant_hi(K0 * c_psi2_exact * moment_val(p_mul(Pmax_p, arch_inner)), D24)

    # J5 auxiliary constant checks
    e_m1_hi = exp_iv(Q(-1), D20)[2]
    req((big(69) // big(28)) + e_m1_hi <= b0_ub, "b0_gamma_third_upper too small")
    z210_prod_hi = Q(4)
    for p in (2, 3, 5, 7)
        p_m43_lo = rpow_iv(big(p) // big(1), -4, 3, D20)[1]
        z210_prod_hi *= (Q(1) - p_m43_lo)
    end
    req(z210_prod_hi <= z210_ub, "zeta210_four_thirds_upper too small")
    one_m_invU = Q(1) - inv(U)
    req(Q(1) < (big(44) // big(270)) * U, "j=1 Eq. (22) check failed")
    eq22_lhs = (big(44) // big(270)) // (one_m_invU * one_m_invU) + (big(1) // big(2))
    req(eq22_lhs <= eq22_c, "eq22_const_upper too small")
    req(big(4) * ah < Q(1), "4*ah < 1 required")
    hm_c_hi = quant_hi(exp_iv(big(4) * ah - Q(1), D20)[2] // big(4), D18)

    function b_fn(i::Int)::Q
        val = b0_ub
        if i > 0
            for ki in 0:i
                val *= big(3 * ki + 1) // big(3)
            end
        end
        return val
    end

    function m_fn(j::Int)::Q
        acc = Q(0)
        for i in 0:j
            acc += binomial(big(j), big(i)) * b_fn(i) * b_fn(j - i)
        end
        return acc
    end

    z0_m43_hi = rpow_iv(z0_lo, -4, 3, D20)[2]
    J5_poly = p_mul(Pmax_p, p_add(ONE_p, p_scale(H_poly, Q(3))))
    J5_Nsum = Q(0)
    for ((i, _), cf) in J5_poly
        J5_Nsum += cf * m_fn(i)
    end
    J5 = quant_hi(
        big(4) * ((big(1) // big(2)) + eq22_c // U) * hm_c_hi * ((Q(1) + eps)^2) * (t^4) * z210_ub * z0_m43_hi // U * J5_Nsum,
        D24,
    )

    J6_sum = Q(0)
    for ((i, _), cf) in Pmax_p
        J6_sum += cf * factorial(big(i))
    end
    J6 = quant_hi(
        ((a * a - (big(1) // big(4))) // big(4)) * ((Q(1) + eps)^2) * (t^4) // (U * U) *
        big(4) * ((big(1) // big(2)) + inv(z0_lo)) * J6_sum // z0_lo,
        D24,
    )

    second_ub = J1 + J2 + J3 + J4 + J5 + J6
    req(second_ub > 0, "second_ub <= 0")

    _, sqrt_AB_hi = sqrt_iv(first_ub * second_ub, D28)
    zeros_ub = quant_hi(big(8) * delta * F0_hi * sqrt_AB_hi, D20)
    total_ub = B_rem + pole_ub + zeros_ub
    req(total_ub < claimed_ub, "certified total >= claimed_upper_bound")
    req(claimed_ub < (big(2076299) // big(1000000)), "claimed_upper_bound does not beat live SOTA [Tir2026-81a]")

    return Dict{String, Any}(
        "claimed_upper_bound" => claimed_ub,
        "certified_total_ub" => total_ub,
        "margin" => claimed_ub - total_ub,
        "B_rem" => B_rem,
        "pole_ub" => pole_ub,
        "zeros_ub" => zeros_ub,
        "c_err_z0" => c_err_z0,
        "c_err_z0h" => c_err_z0h,
    )
end

function rat_dec(x::Q, digits::Int = 14)::String
    sgn = x < 0 ? "-" : ""
    ax = abs(x)
    sc = big(10)^digits
    scaled = fld(numerator(ax) * sc, denominator(ax))
    whole = fld(scaled, sc)
    frac = lpad(string(rem(scaled, sc)), digits, '0')
    return sgn * string(whole) * "." * frac
end

# ---------------------------------------------------------------------------
# 15 Built-In Adversarial Negative Controls
# ---------------------------------------------------------------------------
function run_negative_controls(valid_cert::Dict{String, Any}, raw_text::String)::Int
    passed = 0
    function expect_reject(label::String, fn::Function, substr::String = "")
        rejected = false
        try
            fn()
        catch e
            if e isa CertRejectError
                if !isempty(substr) && !occursin(substr, e.msg)
                    throw(CertRejectError("WRONG REJECT REASON in " * label * ": " * e.msg))
                end
                rejected = true
            else
                throw(CertRejectError("UNEXPECTED EXCEPTION in " * label * ": " * string(typeof(e))))
            end
        end
        req(rejected, "NEGATIVE CONTROL FAILED TO REJECT: " * label)
        passed += 1
    end

    expect_reject("NC1_dup_key_root", () -> parse_strict_json("{\"a\": 1, \"a\": 2}"))
    expect_reject("NC2_dup_key_nested", () -> parse_strict_json("{\"outer\": {\"k\": \"1\", \"k\": \"2\"}}"))
    expect_reject("NC3_json_float_decimal", () -> parse_strict_json("{\"x\": 1.25}"))
    expect_reject("NC4_json_float_sci_upper", () -> parse_strict_json("{\"x\": 1E-5}"))
    expect_reject("NC5_json_nan", () -> parse_strict_json("{\"x\": NaN}"))

    c6 = deepcopy(valid_cert)
    c6["analytic_parameters"]["K_cut_small_k"] = big(1) << 63
    expect_reject("NC6_int64_wrap_2p63", () -> verify_certificate(c6))

    c7 = deepcopy(valid_cert)
    c7["claimed_upper_bound"] = "2076096/1000000"
    expect_reject("NC7_forged_claimed_ub", () -> verify_certificate(c7))

    c8 = deepcopy(valid_cert)
    c8["analytic_parameters"]["c_shift"] = "160000/100000"
    expect_reject("NC8_invalid_c_shift", () -> verify_certificate(c8))

    c9 = deepcopy(valid_cert)
    c9["analytic_parameters"]["a"] = "560/1000"
    expect_reject("NC9_invalid_a_Hm_neg", () -> verify_certificate(c9))

    c10 = deepcopy(valid_cert)
    c10["analytic_parameters"]["C_E_pow"] = "11/100"
    expect_reject("NC10_forged_C_E_pow", () -> verify_certificate(c10))

    c11 = deepcopy(valid_cert)
    c11["discrepancy_mod210_claimed"]["M_max"] = "52/35"
    expect_reject("NC11_forged_M_max", () -> verify_certificate(c11))

    c12 = deepcopy(valid_cert)
    c12["analytic_parameters"]["b0_gamma_third_upper"] = "280/100"
    expect_reject("NC12_forged_b0_gamma", () -> verify_certificate(c12))

    c13 = deepcopy(valid_cert)
    c13["analytic_parameters"]["w0_psi"] = "10000000000"
    expect_reject("NC13_neg_q_shift", () -> verify_certificate(c13), "q_shift_lo")

    c14 = deepcopy(valid_cert)
    c14["analytic_parameters"]["c_shift"] = "-2"
    c14["analytic_parameters"]["a"] = "3/5"
    expect_reject("NC14_neg_shift_G", () -> verify_certificate(c14), "shift_G_lo")

    c15 = deepcopy(valid_cert)
    c15["claimed_upper_bound"] = "2076300/1000000"
    expect_reject("NC15_worse_than_sota", () -> verify_certificate(c15), "SOTA")

    reparsed = parse_strict_json(raw_text)
    req(reparsed isa Dict{String, Any}, "reparse check failed")
    return passed
end

function main()
    pos_args = [a for a in ARGS if !startswith(a, "--")]
    run_ncs = !("--no-nc" in ARGS)
    cert_path = length(pos_args) >= 1 ? abspath(pos_args[1]) : joinpath(@__DIR__, "c81a_ub_cert.json")
    raw_text = read(cert_path, String)
    cert = parse_strict_json(raw_text)
    res = verify_certificate(cert)
    nc_passed = run_ncs ? run_negative_controls(cert, raw_text) : 0

    println("ENGINE2_C81A_UB: PASS")
    println("  claimed_upper_bound = ", res["claimed_upper_bound"], " (", rat_dec(res["claimed_upper_bound"], 10), ")")
    println("  certified_total_ub  = ", rat_dec(res["certified_total_ub"], 14))
    println("  safety_margin       = +", rat_dec(res["margin"], 14))
    println("  B_rem               = ", rat_dec(res["B_rem"], 14))
    println("  pole_ub             = ", rat_dec(res["pole_ub"], 14))
    println("  zeros_ub            = ", rat_dec(res["zeros_ub"], 14))
    println("  c_err(z0, z0/2)     = (", rat_dec(res["c_err_z0"], 8), ", ", rat_dec(res["c_err_z0h"], 8), ")")
    if run_ncs
        println("  negative_controls   = ", nc_passed, "/15 REJECTED")
    end
end

try
    main()
catch e
    if e isa CertRejectError
        println(stderr, "REJECTED: ", e.msg)
        exit(1)
    else
        rethrow(e)
    end
end
