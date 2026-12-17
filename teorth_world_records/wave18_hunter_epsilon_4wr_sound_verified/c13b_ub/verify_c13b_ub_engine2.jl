#!/usr/bin/env julia
#=
Engine 2 Independent Pure-Stdlib Julia Verifier for C_13b UB (WR #56).
Lebesgue Universal Covering Constant: C_13b < 844082253048 / 10^12.

Zero-trust design invariants:
  - Pure Julia stdlib only (no external packages).
  - ZERO `@assert`, ZERO `Float64`/`Float32`, ZERO float literals.
  - Uses 256-bit MPFR `BigFloat` with explicit directed rounding (`RoundDown`/`RoundUp`)
    plus exact `BigInt`/`Rational{BigInt}` for parameter parsing and final comparisons.
  - Verifies all 8 geometric & analytic checks + 48x48 Subdivided Chord Lemma (2,304 boxes).
  - Runs 6 built-in forged negative controls and confirms 6/6 reject cleanly.
=#

setprecision(BigFloat, 256)

struct VerifError <: Exception
    msg::String
end

@inline function req(cond::Bool, msg::String)
    if !cond
        throw(VerifError(msg))
    end
end

# Directed-rounding 256-bit MPFR interval
struct BI
    lo::BigFloat
    hi::BigFloat
    function BI(l::BigFloat, h::BigFloat)
        if isnan(l) || isnan(h) || !(l <= h)
            throw(VerifError("invalid BI interval"))
        end
        new(l, h)
    end
end

function bi_of_int(n::Integer)::BI
    l = BigFloat(n, RoundDown)
    h = BigFloat(n, RoundUp)
    return BI(l, h)
end

function bi_of_rat(q::Rational{BigInt})::BI
    num_l = BigFloat(numerator(q), RoundDown)
    num_h = BigFloat(numerator(q), RoundUp)
    den_l = BigFloat(denominator(q), RoundDown)
    den_h = BigFloat(denominator(q), RoundUp)
    if numerator(q) >= 0
        l = setrounding(BigFloat, RoundDown) do; num_l / den_h; end
        h = setrounding(BigFloat, RoundUp) do; num_h / den_l; end
    else
        l = setrounding(BigFloat, RoundDown) do; num_l / den_l; end
        h = setrounding(BigFloat, RoundUp) do; num_h / den_h; end
    end
    return BI(l, h)
end

Base.:-(a::BI) = BI(-a.hi, -a.lo)

function Base.:+(a::BI, b::BI)::BI
    l = setrounding(BigFloat, RoundDown) do; a.lo + b.lo; end
    h = setrounding(BigFloat, RoundUp) do; a.hi + b.hi; end
    return BI(l, h)
end
Base.:+(a::BI, n::Integer) = a + bi_of_int(n)
Base.:+(n::Integer, a::BI) = bi_of_int(n) + a

Base.:-(a::BI, b::BI) = a + (-b)
Base.:-(a::BI, n::Integer) = a + (-bi_of_int(n))
Base.:-(n::Integer, a::BI) = bi_of_int(n) + (-a)

function Base.:*(a::BI, b::BI)::BI
    l = setrounding(BigFloat, RoundDown) do
        min(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    end
    h = setrounding(BigFloat, RoundUp) do
        max(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    end
    return BI(l, h)
end
Base.:*(a::BI, n::Integer) = a * bi_of_int(n)
Base.:*(n::Integer, a::BI) = bi_of_int(n) * a

function Base.:/(a::BI, b::BI)::BI
    req(b.lo > 0, "division by non-positive BI")
    inv_l = setrounding(BigFloat, RoundDown) do; BigFloat(1) / b.hi; end
    inv_h = setrounding(BigFloat, RoundUp) do; BigFloat(1) / b.lo; end
    return a * BI(inv_l, inv_h)
end
Base.:/(a::BI, n::Integer) = a / bi_of_int(n)
Base.:/(n::Integer, a::BI) = bi_of_int(n) / a

function bi_sqrt(a::BI)::BI
    req(a.lo >= 0, "sqrt of negative BI")
    l = setrounding(BigFloat, RoundDown) do; sqrt(a.lo); end
    h = setrounding(BigFloat, RoundUp) do; sqrt(a.hi); end
    return BI(l, h)
end

@inline function pos_bi(xs...)
    for x in xs
        if !(x.lo > 0)
            throw(VerifError("positivity failed"))
        end
    end
end

const BI_ZERO = bi_of_int(0)
const BI_ONE = bi_of_int(1)
const BI_HALF = bi_of_rat(BigInt(1) // BigInt(2))
const BI_UNIT = BI(BigFloat(-1), BigFloat(1))
const BI_NONNEG = BI(BigFloat(0), BigFloat(1))

# Degree-N Taylor model on [-1, 1]
struct TM
    a::Vector{BI}
end

function tm_const(c::BI, ord::Int)::TM
    v = fill(BI_ZERO, ord + 1)
    v[1] = c
    return TM(v)
end

Base.:-(p::TM) = TM([-c for c in p.a])
Base.:+(p::TM, q::TM) = TM([p.a[i] + q.a[i] for i in eachindex(p.a)])
Base.:+(p::TM, c::BI) = TM([i == 1 ? p.a[1] + c : p.a[i] for i in eachindex(p.a)])
Base.:+(c::BI, p::TM) = p + c
Base.:-(p::TM, q::TM) = p + (-q)
Base.:-(p::TM, c::BI) = p + (-c)
Base.:-(c::BI, p::TM) = c + (-p)
Base.:*(p::TM, c::BI) = TM([x * c for x in p.a])
Base.:*(c::BI, p::TM) = p * c
Base.:*(p::TM, n::Integer) = p * bi_of_int(n)
Base.:*(n::Integer, p::TM) = p * bi_of_int(n)

function Base.:*(p::TM, q::TM)::TM
    ord = length(p.a) - 1
    c = fill(BI_ZERO, ord + 1)
    for i in 0:ord
        ai = p.a[i + 1]
        for j in 0:ord
            k = i + j
            prod = ai * q.a[j + 1]
            if k <= ord
                c[k + 1] = c[k + 1] + prod
            else
                c[ord + 1] = c[ord + 1] + prod * (isodd(k - ord) ? BI_UNIT : BI_NONNEG)
            end
        end
    end
    return TM(c)
end

function tm_value(p::TM)::BI
    ord = length(p.a) - 1
    ev = BI_ZERO
    for k in ord:-2:0
        ev = p.a[k + 1] + ev * BI_NONNEG
    end
    od = BI_ZERO
    start_o = isodd(ord) ? ord : ord - 1
    for k in start_o:-2:1
        od = p.a[k + 1] + od * BI_NONNEG
    end
    return ev + BI_UNIT * od
end

function Base.:/(p::TM, q::TM)::TM
    ord = length(p.a) - 1
    res = fill(BI_ZERO, ord + 1)
    for i in 0:(ord - 1)
        s = BI_ZERO
        for j in 0:(i - 1)
            s = s + q.a[i - j + 1] * res[j + 1]
        end
        res[i + 1] = (p.a[i + 1] - s) / q.a[1]
    end
    ptm = TM(res)
    rem = (p - ptm * q).a[ord + 1] / tm_value(q)
    res[ord + 1] = rem
    return TM(res)
end
Base.:/(c::BI, q::TM) = tm_const(c, length(q.a) - 1) / q
Base.:/(p::TM, c::BI) = p * (BI_ONE / c)

function tm_sqrt(p::TM)::TM
    ord = length(p.a) - 1
    res = fill(BI_ZERO, ord + 1)
    res[1] = bi_sqrt(p.a[1])
    two_q0 = bi_of_int(2) * res[1]
    for i in 1:(ord - 1)
        s = BI_ZERO
        for j in 1:(i - 1)
            s = s + res[i - j + 1] * res[j + 1]
        end
        res[i + 1] = (p.a[i + 1] - s) / two_q0
    end
    ptm = TM(res)
    rem = (p - ptm * ptm).a[ord + 1] / (bi_sqrt(tm_value(p)) + tm_value(ptm))
    res[ord + 1] = rem
    return TM(res)
end

function tm_mean(p::TM)::BI
    ord = length(p.a) - 1
    req(iseven(ord), "order must be even")
    acc = BI_ZERO
    for k in 0:2:ord
        acc = acc + p.a[k + 1] / bi_of_int(k + 1)
    end
    return acc
end

# 2nd-order Jet over TM
struct Jet
    x::TM
    d::TM
    e::TM
end

jet_const(c::BI, ord::Int) = Jet(tm_const(c, ord), tm_const(BI_ZERO, ord), tm_const(BI_ZERO, ord))
Base.:-(j::Jet) = Jet(-j.x, -j.d, -j.e)
Base.:+(a::Jet, b::Jet) = Jet(a.x + b.x, a.d + b.d, a.e + b.e)
Base.:+(a::Jet, c::BI) = Jet(a.x + c, a.d, a.e)
Base.:+(c::BI, a::Jet) = a + c
Base.:-(a::Jet, b::Jet) = a + (-b)
Base.:-(a::Jet, c::BI) = a + (-c)
Base.:-(c::BI, a::Jet) = c + (-a)
Base.:*(a::Jet, c::BI) = Jet(a.x * c, a.d * c, a.e * c)
Base.:*(c::BI, a::Jet) = a * c
Base.:*(a::Jet, n::Integer) = a * bi_of_int(n)
Base.:*(n::Integer, a::Jet) = a * bi_of_int(n)
Base.:*(a::Jet, b::Jet) = Jet(a.x * b.x, a.x * b.d + a.d * b.x, a.x * b.e + bi_of_int(2) * a.d * b.d + a.e * b.x)
function Base.:/(a::Jet, b::Jet)::Jet
    q0 = a.x / b.x
    q1 = (a.d - q0 * b.d) / b.x
    q2 = (a.e - bi_of_int(2) * q1 * b.d - q0 * b.e) / b.x
    return Jet(q0, q1, q2)
end
Base.:/(c::BI, b::Jet) = jet_const(c, length(b.x.a) - 1) / b
function jet_sqrt(a::Jet)::Jet
    q0 = tm_sqrt(a.x)
    two_q0 = bi_of_int(2) * q0
    q1 = a.d / two_q0
    q2 = (a.e - bi_of_int(2) * q1 * q1) / two_q0
    return Jet(q0, q1, q2)
end

# Generic arithmetic helpers for BI / TM / Jet
g_sqrt(x::BI) = bi_sqrt(x)
g_sqrt(x::TM) = tm_sqrt(x)
g_sqrt(x::Jet) = jet_sqrt(x)

v_add(a, b) = (a[1] + b[1], a[2] + b[2])
v_sub(a, b) = (a[1] - b[1], a[2] - b[2])
v_mul(t, a) = (t * a[1], t * a[2])
v_J(a) = (-a[2], a[1])
v_dot(a, b) = a[1] * b[1] + a[2] * b[2]
v_det(a, b) = v_dot(v_J(a), b)
v_rot(a, b) = (a[1] * b[1] - a[2] * b[2], a[2] * b[1] + a[1] * b[2])

const R_VAL = bi_sqrt(bi_of_int(3)) / bi_of_int(2)
const U_VEC = (BI_ONE, BI_ZERO)
const V_VEC = (BI_HALF, R_VAL)
const W_VEC = (-BI_HALF, R_VAL)
const J_VEC = v_J(V_VEC)
const K_VEC = v_mul(-1, v_J(W_VEC))

S_op(x) = v_sub(v_mul(bi_of_int(2) * v_dot(x, V_VEC), V_VEC), x)
M_pt(d) = (-BI_HALF, d)
N_pt(b) = v_add(v_mul(-BI_HALF, V_VEC), v_mul(b, J_VEC))
L_pt(c) = v_add(v_mul(-BI_HALF, W_VEC), v_mul(c, K_VEC))

function D_fn(c)
    lv = L_pt(c)
    dx = lv[1] + BI_HALF
    return lv[2] + g_sqrt(BI_ONE - dx * dx)
end

function B_fn(x)
    t = v_dot(V_VEC, x) + BI_HALF
    return v_dot(J_VEC, x) - g_sqrt(BI_ONE - t * t)
end

function C_fn(x)
    t = v_dot(W_VEC, x) + BI_HALF
    return v_dot(K_VEC, x) - g_sqrt(BI_ONE - t * t)
end

function meet_fn(m_pt, l_pt)
    hv = v_sub(l_pt, m_pt)
    d2 = v_dot(hv, hv)
    return v_add(v_mul(BI_HALF, v_add(m_pt, l_pt)), v_mul(g_sqrt(BI_ONE / d2 - BI_HALF * BI_HALF), v_J(hv)))
end

X_fn(b, c) = meet_fn(N_pt(b), L_pt(c))

function half_angle(m::BI)
    den = BI_ONE + m * m
    return ((BI_ONE - m * m) / den, (bi_of_int(2) * m) / den)
end

rightturn_normal(x, y) = v_mul(-1, v_J(v_sub(y, x)))

function ordered_vecs(vecs...)
    for i in 2:(length(vecs) - 1)
        pos_bi(v_det(vecs[1], vecs[i]), v_det(vecs[i], vecs[end]))
    end
    for i in 1:(length(vecs) - 1)
        pos_bi(v_det(vecs[i], vecs[i + 1]), v_dot(vecs[i], vecs[i + 1]))
    end
end

# Strict zero-dependency recursive-descent JSON parser (rejects ALL floats including ., e, E and ALL duplicate keys!)
function json_parse_strict(txt::String)
    n = lastindex(txt)
    pos = firstindex(txt)
    function skip_ws()
        while pos <= n && txt[pos] in (' ', '\t', '\n', '\r')
            pos = nextind(txt, pos)
        end
    end
    function parse_str()
        req(pos <= n && txt[pos] == '"', "expected quote")
        pos = nextind(txt, pos)
        buf = IOBuffer()
        while pos <= n
            ch = txt[pos]; pos = nextind(txt, pos)
            if ch == '"'
                return String(take!(buf))
            elseif ch == '\\'
                req(pos <= n, "unterminated escape")
                ch2 = txt[pos]; pos = nextind(txt, pos)
                write(buf, ch2)
            else
                write(buf, ch)
            end
        end
        throw(VerifError("unterminated string"))
    end
    function parse_val()
        skip_ws(); req(pos <= n, "unexpected EOF")
        ch = txt[pos]
        if ch == '"'
            return parse_str()
        elseif ch == '{'
            pos = nextind(txt, pos)
            d = Dict{String, Any}()
            skip_ws(); req(pos <= n, "unexpected EOF in object")
            if txt[pos] == '}'; pos = nextind(txt, pos); return d; end
            while true
                skip_ws(); k = parse_str()
                req(!haskey(d, k), "duplicate JSON key forbidden: " * k)
                skip_ws(); req(pos <= n && txt[pos] == ':', "expected colon"); pos = nextind(txt, pos)
                d[k] = parse_val()
                skip_ws(); req(pos <= n, "unexpected EOF in object")
                if txt[pos] == ','
                    pos = nextind(txt, pos)
                elseif txt[pos] == '}'
                    pos = nextind(txt, pos); return d
                else
                    throw(VerifError("expected , or }"))
                end
            end
        elseif ch == '['
            pos = nextind(txt, pos)
            arr = Any[]
            skip_ws(); req(pos <= n, "unexpected EOF in array")
            if txt[pos] == ']'; pos = nextind(txt, pos); return arr; end
            while true
                push!(arr, parse_val())
                skip_ws(); req(pos <= n, "unexpected EOF in array")
                if txt[pos] == ','
                    pos = nextind(txt, pos)
                elseif txt[pos] == ']'
                    pos = nextind(txt, pos); return arr
                else
                    throw(VerifError("expected , or ]"))
                end
            end
        elseif startswith(SubString(txt, pos), "true")
            pos = nextind(txt, pos, 4); return true
        elseif startswith(SubString(txt, pos), "false")
            pos = nextind(txt, pos, 5); return false
        elseif startswith(SubString(txt, pos), "null")
            pos = nextind(txt, pos, 4); return nothing
        else
            s0 = pos
            while pos <= n && !(txt[pos] in (',', ']', '}', ' ', '\t', '\n', '\r'))
                pos = nextind(txt, pos)
            end
            tok = txt[s0:prevind(txt, pos)]
            req(!isempty(tok), "empty number token")
            req(!occursin('.', tok) && !occursin('e', tok) && !occursin('E', tok), "JSON float literal forbidden: " * tok)
            val = tryparse(BigInt, tok)
            req(val !== nothing, "invalid integer token: " * tok)
            return val
        end
    end
    v = parse_val()
    skip_ws(); req(pos > n, "trailing tokens in JSON")
    return v
end

function to_rat_strict(pair, nm::String)::Rational{BigInt}
    req(pair isa Vector && length(pair) == 2, nm * ": expected [num, den]")
    req(pair[1] isa BigInt && pair[2] isa BigInt && pair[2] > 0, nm * ": bad integer rational")
    return (pair[1]::BigInt) // (pair[2]::BigInt)
end

function to_int_strict(v, nm::String)::Int
    req(v isa BigInt, nm * ": expected integer")
    return Int(v::BigInt)
end

function extract_cert_fields(txt::String)::Dict{String, Any}
    root = json_parse_strict(txt)
    req(root isa Dict{String, Any}, "top-level JSON must be object")
    req(get(root, "constant_id", "") == "C_13b" && get(root, "direction", "") == "UB", "bad constant header")
    req(haskey(root, "parameters") && root["parameters"] isa Dict{String, Any}, "missing parameters object")
    req(haskey(root, "area_enclosure_20dp") && root["area_enclosure_20dp"] isa Dict{String, Any}, "missing area_enclosure_20dp object")
    req(haskey(root, "prior_live_wr") && root["prior_live_wr"] isa Dict{String, Any}, "missing prior_live_wr object")
    req(haskey(root, "claimed_bound"), "missing claimed_bound")
    params = root["parameters"]::Dict{String, Any}
    enc = root["area_enclosure_20dp"]::Dict{String, Any}
    prior = root["prior_live_wr"]::Dict{String, Any}
    for k in ("a", "b0", "c0", "tan_delta_half", "subdivision_Mx", "subdivision_My", "taylor_order")
        req(haskey(params, k), "missing parameters." * k)
    end
    req(haskey(enc, "lo") && haskey(enc, "hi"), "missing area_enclosure_20dp bounds")
    req(haskey(prior, "bound"), "missing prior_live_wr.bound")
    return Dict{String, Any}(
        "a" => to_rat_strict(params["a"], "parameters.a"),
        "b0" => to_rat_strict(params["b0"], "parameters.b0"),
        "c0" => to_rat_strict(params["c0"], "parameters.c0"),
        "td" => to_rat_strict(params["tan_delta_half"], "parameters.tan_delta_half"),
        "Mx" => to_int_strict(params["subdivision_Mx"], "parameters.subdivision_Mx"),
        "My" => to_int_strict(params["subdivision_My"], "parameters.subdivision_My"),
        "order" => to_int_strict(params["taylor_order"], "parameters.taylor_order"),
        "claimed" => to_rat_strict(root["claimed_bound"], "claimed_bound"),
        "enc_lo" => to_rat_strict(enc["lo"], "area_enclosure_20dp.lo"),
        "enc_hi" => to_rat_strict(enc["hi"], "area_enclosure_20dp.hi"),
        "prior" => to_rat_strict(prior["bound"], "prior_live_wr.bound"),
    )
end

function parse_cert_fields(path::String)
    return extract_cert_fields(read(path, String))
end

function verify_c13b(d::Dict{String, Any}; quiet::Bool=false)
    a_q::Rational{BigInt} = d["a"]
    b0_q::Rational{BigInt} = d["b0"]
    c0_q::Rational{BigInt} = d["c0"]
    td_q::Rational{BigInt} = d["td"]
    Mx::Int = d["Mx"]
    My::Int = d["My"]
    ord::Int = d["order"]
    claimed_q::Rational{BigInt} = d["claimed"]
    enc_lo_q::Rational{BigInt} = d["enc_lo"]
    enc_hi_q::Rational{BigInt} = d["enc_hi"]
    prior_q::Rational{BigInt} = d["prior"]

    req(claimed_q < prior_q, "claimed does not beat prior WR")
    req(enc_lo_q < enc_hi_q && enc_hi_q <= claimed_q, "enclosure inconsistent")
    req(Mx >= 1 && My >= 1 && ord >= 20 && iseven(ord), "bad grid or order")

    a = bi_of_rat(a_q)
    b0 = bi_of_rat(b0_q)
    c0 = bi_of_rat(c0_q)
    td = bi_of_rat(td_q)

    d0 = D_fn(c0)
    R = X_fn(b0, c0)
    U = X_fn(-b0, d0)
    Q = L_pt(a)
    G = L_pt(D_fn(a))
    I0 = X_fn(a, a)
    hv = v_sub(R, Q)
    h2 = v_dot(hv, hv)
    pos_bi(h2 - BI_ONE)
    T = v_add(Q, v_mul(BI_ONE / h2, v_sub(hv, v_mul(bi_sqrt(h2 - BI_ONE), v_J(hv)))))

    function reflected_curve(s)
        x = v_add(R, v_mul((s + BI_ONE) * BI_HALF, v_sub(T, R)))
        return X_fn(-B_fn(x), D_fn(C_fn(x)))
    end

    p = half_angle(bi_of_int(-2) * a)
    q = v_rot(V_VEC, p)
    f = (-R_VAL, BI_HALF)
    e0 = (-R_VAL, -BI_HALF)
    Eminus = (-p[1], p[2])
    Aminus = S_op(q)
    B_pt = (BI_HALF, R_VAL / bi_of_int(3))
    F_pt = (-BI_HALF, R_VAL / bi_of_int(3))
    D0 = (BI_ZERO, bi_of_int(-2) * R_VAL / bi_of_int(3))
    Z = (BI_HALF, -a)
    Zb = v_add(N_pt(-a), V_VEC)
    H = v_sub(Z, U_VEC)
    R0 = v_mul(BI_HALF / v_dot(v_mul(-1, p), f), f)
    r0_dx = BI_HALF - R0[1]
    s0 = bi_sqrt(BI_ONE - r0_dx * r0_dx) - R0[2]
    Zs = (BI_HALF, -s0)
    proj = BI_HALF - v_dot(e0, Z)
    Ue = v_add(Z, v_sub(v_mul(proj, e0), v_mul(bi_sqrt(BI_ONE - proj * proj), v_J(e0))))
    Te = meet_fn(Zs, Zb)
    Ie = v_sub(Zb, q)
    Ic = v_add(M_pt(a), p)
    Pr = v_add(N_pt(a), V_VEC)
    Pl = v_add(G, W_VEC)
    V = reflected_curve(BI_ONE)

    # 1. Curve via degree-24 Taylor-Jet
    s_coeffs = fill(BI_ZERO, ord + 1)
    s_coeffs[2] = BI_ONE
    s_jet = Jet(TM(s_coeffs), tm_const(BI_ONE, ord), tm_const(BI_ZERO, ord))
    y_c = reflected_curve(s_jet)
    z_c = (y_c[1].x, y_c[2].x)
    d_c = (y_c[1].d, y_c[2].d)
    e_c = (y_c[1].e, y_c[2].e)
    cross = tm_value(v_det(d_c, e_c))
    x_c = v_add(R, v_mul((s_jet.x + BI_ONE) * BI_HALF, v_sub(T, R)))
    yn = v_sub(z_c, N_pt(-B_fn(x_c)))
    yl = v_sub(z_c, L_pt(D_fn(C_fn(x_c))))
    pos_bi(-tm_value(d_c[1]), -tm_value(d_c[2]), cross, tm_value(v_dot(yn, J_VEC)), tm_value(v_dot(yl, K_VEC)))
    curved_int = tm_mean(v_det(z_c, d_c))

    # 2. Boundary ordering & convexity
    ordered_vecs(v_mul(-1, U_VEC), v_sub(Ue, Z), rightturn_normal(Ue, Te), v_sub(Te, Zb), v_mul(-1, q), v_mul(-1, V_VEC))
    ordered_vecs(v_mul(-1, V_VEC), v_mul(-1, W_VEC))
    ordered_vecs(v_mul(-1, W_VEC), v_sub(G, M_pt(a)), p, U_VEC)
    ordered_vecs(U_VEC, V_VEC)
    j_m1 = Jet(tm_const(-BI_ONE, ord), tm_const(BI_ONE, ord), tm_const(BI_ZERO, ord))
    y_m1 = reflected_curve(j_m1)
    d0_c = (tm_value(y_m1[1].d), tm_value(y_m1[2].d))
    g0 = v_mul(-1, v_J(d0_c))
    ordered_vecs(V_VEC, v_sub(I0, N_pt(a)), v_sub(I0, Q), v_sub(T, Q), rightturn_normal(R, U), g0, v_sub(V, G), W_VEC)
    ordered_vecs(W_VEC, v_mul(-1, U_VEC))
    pos_bi(h2 - BI_ONE, v_dot(v_sub(R, T), v_J(v_sub(T, Q))))
    for (x_e, y_e) in [
        (F_pt, H), (Ue, Te), (Ie, N_pt(a)), (N_pt(a), D0), (D0, G),
        (Ic, Z), (Z, B_pt), (B_pt, Pr), (T, R), (R, U), (Pl, F_pt),
    ]
        pos_bi(v_det(x_e, y_e))
    end

    # 3. Sprague
    pos_bi(-p[2], v_dot(v_mul(-1, q), J_VEC), v_dot(V_VEC, v_J(q)), v_dot(U_VEC, v_J(p)))
    pos_bi(
        -v_sub(Ue, Z)[2], v_dot(v_sub(Te, Zb), v_J(q)),
        -v_dot(v_sub(G, M_pt(a)), v_J(p)), v_dot(v_sub(I0, N_pt(a)), J_VEC), v_dot(v_sub(V, G), K_VEC),
    )
    pos_bi(v_dot(v_sub(G, M_pt(a)), K_VEC))

    # 4. Lower chord
    pos_bi(v_dot(e0, Te) - BI_HALF, v_dot(Eminus, Ue) - BI_HALF, v_dot(Eminus, Te) - BI_HALF)
    pos_bi(-v_dot(p, v_J(f)), -v_dot(p, f) - R_VAL, -p[2], p[1])
    pos_bi(a - s0, s0, -s0 - Ue[2], -s0 - Te[2], v_dot(v_sub(Te, Zs), v_sub(Ue, Te)))
    hl = v_sub(R0, Zs)
    wedge = v_dot(hl, v_J(f)) * v_dot(v_mul(-1, p), f) - v_dot(hl, f) * v_dot(v_mul(-1, p), v_J(f))
    pos_bi(hl[2], v_dot(hl, f), wedge)

    # 5. Top
    pos_bi(a, b0, c0 - a, d0 - c0, D_fn(a) - d0, R_VAL / bi_of_int(3) - D_fn(a), R_VAL + bi_of_int(2) * a - R_VAL / bi_of_int(3))
    pos_bi(
        Aminus[1], Aminus[2], -v_sub(I0, Q)[1], v_sub(I0, Q)[2],
        -v_sub(T, Q)[1], v_sub(T, Q)[2], -v_sub(V, G)[1], v_sub(V, G)[2],
    )
    tr_d = v_sub(T, R); ru_d = v_sub(R, U)
    pos_bi(tr_d[1], tr_d[2], ru_d[1], ru_d[2])
    for pt in (I0, T, R, U, V)
        pos_bi(v_dot(pt, Aminus) - BI_HALF)
    end
    pos_bi(
        -V[1], V[2], v_dot(V_VEC, V) + BI_HALF - R_VAL, v_dot(K_VEC, V),
        v_dot(V_VEC, I0) + BI_HALF - R_VAL, BI_HALF - v_dot(V_VEC, I0), v_dot(W_VEC, I0), v_dot(J_VEC, I0),
    )
    pos_bi(
        v_dot(v_sub(I0, N_pt(a)), J_VEC), v_dot(v_sub(I0, Q), K_VEC), v_dot(v_sub(T, Q), K_VEC),
        v_dot(v_sub(R, L_pt(c0)), K_VEC), v_dot(v_sub(R, N_pt(b0)), J_VEC),
        v_dot(v_sub(U, L_pt(d0)), K_VEC), v_dot(v_sub(U, N_pt(-b0)), J_VEC),
    )
    pos_bi(
        v_dot(v_sub(R, N_pt(b0)), v_sub(T, R)),
        v_dot(v_sub(R, L_pt(c0)), v_sub(U, R)),
        v_dot(v_sub(U, N_pt(-b0)), v_sub(R, U)),
    )
    pos_bi(B_fn(T) - b0, a - B_fn(T))
    for pt in (I0, T, R, U)
        tv = v_dot(V_VEC, pt) + BI_HALF
        tw = v_dot(W_VEC, pt) + BI_HALF
        pos_bi(BI_ONE - tv * tv, BI_ONE - tw * tw)
    end

    # 6. Symmetries
    ang = Dict("A" => 90, "B" => 30, "C" => 330, "D" => 270, "E" => 210, "F" => 150)
    sgns = Dict("+" => 1, "0" => 0, "-" => -1)
    function check_sym(theta::Int, sgn::Int, pairs)
        for (nl, ol) in pairs
            nx = ang[string(nl[1])]; ns = sgns[string(nl[2])]
            ox = ang[string(ol[1])]; os_ = sgns[string(ol[2])]
            req((mod(sgn * (nx - theta), 360), sgn * ns) == (ox, os_), "symmetry mismatch")
        end
    end
    check_sym(300, -1, (("C+", "C-"), ("E+", "A-"), ("F+", "F-"), ("C-", "C+")))
    check_sym(120, 1, (("C+", "E+"), ("E+", "A+"), ("C-", "E-"), ("A-", "C-")))
    check_sym(240, -1, (("C+", "D-"), ("E+", "B-"), ("E0", "B0"), ("C-", "D+")))
    check_sym(120, -1, (("C+", "F-"), ("E+", "D-"), ("C-", "F+"), ("B+", "A-")))

    # 7. Subdivided Mx x My Chord Lemma on RU x RU
    turn = half_angle(td)
    n0 = v_rot(turn, U_VEC)
    n1 = v_rot(turn, V_VEC)
    n2 = v_rot(turn, W_VEC)
    pos_bi(turn[2], turn[1] - R_VAL)
    neg_n2 = v_mul(-1, n2)
    UR = v_sub(U, R)
    RU = v_sub(R, U)

    min_corner = BigFloat(1000)
    for ix in 0:(Mx - 1)
        xL = v_add(R, v_mul(bi_of_rat(BigInt(ix) // BigInt(Mx)), UR))
        xR = v_add(R, v_mul(bi_of_rat(BigInt(ix + 1) // BigInt(Mx)), UR))
        xm = v_mul(BI_HALF, v_add(xL, xR))
        for iy in 0:(My - 1)
            yL = v_add(U, v_mul(bi_of_rat(BigInt(iy) // BigInt(My)), RU))
            yR = v_add(U, v_mul(bi_of_rat(BigInt(iy + 1) // BigInt(My)), RU))
            ym = v_mul(BI_HALF, v_add(yL, yR))
            bm = B_fn(ym)
            cm = C_fn(ym)
            Pb = v_sub(ym, N_pt(bm))
            Pc = v_sub(ym, L_pt(cm))
            pb_j = v_dot(Pb, J_VEC)
            pc_k = v_dot(Pc, K_VEC)
            pos_bi(pb_j, pc_k)
            pbn = v_dot(Pb, Pb); pcn = v_dot(Pc, Pc)
            req(pbn.lo <= BigFloat(1) && BigFloat(1) <= pbn.hi, "Pb not unit")
            req(pcn.lo <= BigFloat(1) && BigFloat(1) <= pcn.hi, "Pc not unit")
            Gb = v_mul(BI_ONE / pb_j, Pb)
            Gc = v_mul(BI_ONE / pc_k, Pc)
            P1 = meet_fn(M_pt(cm), xm)
            P2 = meet_fn(xm, M_pt(cm))
            P_pt = (v_dot(P1, neg_n2).lo > v_dot(P2, neg_n2).lo) ? P1 : P2
            A_vec = v_sub(P_pt, xm)
            H1_vec = v_sub(P_pt, M_pt(cm))
            an = v_dot(A_vec, A_vec); hn = v_dot(H1_vec, H1_vec)
            req(an.lo <= BigFloat(1) && BigFloat(1) <= an.hi, "A_vec not unit")
            req(hn.lo <= BigFloat(1) && BigFloat(1) <= hn.hi, "H1_vec not unit")
            den_ah = v_det(A_vec, H1_vec)
            pos_bi(den_ah)
            lam = v_det(neg_n2, H1_vec) / den_ah
            mu = v_det(A_vec, neg_n2) / den_ah
            pos_bi(lam, mu, -H1_vec[2])
            gx = v_mul(-lam, A_vec)
            gy = v_add(S_op(n0), v_sub(v_mul(turn[2], Gb), v_mul(mu * H1_vec[2], Gc)))
            c_mid = (
                v_dot(S_op(ym), n0) - v_dot(N_pt(-bm), n1) - BI_HALF
                - lam * (BI_ONE + v_dot(A_vec, xm)) - mu * (BI_ONE + v_dot(H1_vec, M_pt(cm)))
            )
            for xc in (xL, xR)
                pos_bi(v_dot(gx, xc))
                for yc in (yL, yR)
                    pos_bi(v_dot(gy, yc))
                    val = c_mid + v_dot(gx, v_sub(xc, xm)) + v_dot(gy, v_sub(yc, ym))
                    pos_bi(val)
                    if val.lo < min_corner
                        min_corner = val.lo
                    end
                end
            end
        end
    end

    # 8. Exact Area
    function arc_excess(x_pt, y_pt, center)
        u0 = v_sub(x_pt, center)
        u1 = v_sub(y_pt, center)
        si = v_det(u0, u1)
        pos_bi(v_dot(u0, u1), si, BI_ONE - si)
        t_pow = si
        si2 = si * si
        exc = BI_ZERO
        for m in 1:12
            t_pow = t_pow * si2
            coeff = bi_of_rat(binomial(BigInt(2 * m), BigInt(m)) // (BigInt(4)^m * BigInt(2 * m + 1)))
            exc = exc + t_pow * coeff
        end
        return exc + BI_NONNEG * t_pow * si2 / (BI_ONE - si2)
    end

    chain = [F_pt, H, Ue, Te, Ie, N_pt(a), D0, G, Ic, Z, B_pt, Pr, I0, T, R, U, V, Pl, F_pt]
    poly_sum = BI_ZERO
    for i in 1:(length(chain) - 1)
        poly_sum = poly_sum + v_det(chain[i], chain[i + 1])
    end
    polygon = poly_sum / bi_of_int(2)
    arcs_sum = BI_ZERO
    for (p1, p2, cc) in [(H, Ue, Z), (Te, Ie, Zb), (G, Ic, M_pt(a)), (Pr, I0, N_pt(a)), (I0, T, Q), (V, Pl, G)]
        arcs_sum = arcs_sum + arc_excess(p1, p2, cc)
    end
    circles = arcs_sum / bi_of_int(2)
    curved = curved_int - v_det(U, V) / bi_of_int(2)
    area = polygon + circles + curved

    claimed_bi = bi_of_rat(claimed_q)
    enc_lo_bi = bi_of_rat(enc_lo_q)
    enc_hi_bi = bi_of_rat(enc_hi_q)
    req(area.hi < claimed_bi.lo, "area.hi >= claimed_bound")
    req(enc_lo_bi.hi <= area.lo && area.hi <= enc_hi_bi.lo, "area outside declared 20dp enclosure")

    if !quiet
        ten20 = BigInt(10)^20
        lo20 = floor(BigInt, setrounding(BigFloat, RoundDown) do; area.lo * BigFloat(ten20); end)
        hi20 = ceil(BigInt, setrounding(BigFloat, RoundUp) do; area.hi * BigFloat(ten20); end)
        println("PASS C_13b UB Engine 2 (Julia 256-bit MPFR): area in [$(lo20)/$(ten20), $(hi20)/$(ten20)] < $(numerator(claimed_q))/$(denominator(claimed_q))")
        println("  48x48 Chord Lemma min_corner_lo > 0 (verified across $(Mx * My) boxes)")
    end
    return area
end

function run_controls(base::Dict{String, Any}, raw_txt::String)
    ncs = Tuple{String, Dict{String, Any}}[]
    c1 = deepcopy(base); c1["claimed"] = BigInt(844082253047) // BigInt(10)^12; push!(ncs, ("NC1_overclaimed", c1))
    c2 = deepcopy(base); c2["b0"] = BigInt(1802823) // BigInt(50000000); push!(ncs, ("NC2_tampered_b0", c2))
    c3 = deepcopy(base); c3["c0"] = BigInt(12000000) // BigInt(100000000); push!(ncs, ("NC3_c0_below_a", c3))
    c4 = deepcopy(base); c4["td"] = BigInt(0) // BigInt(1); push!(ncs, ("NC4_zero_delta", c4))
    c5 = deepcopy(base); c5["Mx"] = 16; c5["My"] = 16; push!(ncs, ("NC5_coarse_grid", c5))
    c6 = deepcopy(base); c6["prior"] = BigInt(844082000000) // BigInt(10)^12; push!(ncs, ("NC6_forged_prior", c6))
    ok = 0
    for (nm, cfg) in ncs
        rejected = false
        try
            verify_c13b(cfg; quiet=true)
        catch e
            if e isa VerifError
                rejected = true
                ok += 1
                println("  [NC PASS] $(nm): rejected ($(e.msg))")
            else
                rethrow(e)
            end
        end
        if !rejected
            error("CRITICAL FAILURE: $(nm) accepted!")
        end
    end
    # Parser-level forged JSON controls (C13b-D1 decoy spoof & C13b-D2 scientific float)
    raw_ncs = [
        ("NC7_json_decoy_spoof_0_5",
         replace(raw_txt, "\"claimed_bound\": [844082253048, 1000000000000]" => "\"decoy_metadata\": {\"claimed_bound\": [844082253048, 1000000000000]}, \"claimed_bound\": [500000000000, 1000000000000]")),
        ("NC8_json_sci_float_1e5",
         replace(raw_txt, "\"wr_index\": 56" => "\"wr_index\": 56, \"hidden_sci_float\": 1e5")),
    ]
    for (nm, forged_txt) in raw_ncs
        rejected = false
        try
            d_forged = extract_cert_fields(forged_txt)
            verify_c13b(d_forged; quiet=true)
        catch e
            if e isa VerifError
                rejected = true
                ok += 1
                println("  [NC PASS] $(nm): rejected ($(e.msg))")
            else
                rethrow(e)
            end
        end
        if !rejected
            error("CRITICAL FAILURE: $(nm) accepted!")
        end
    end
    return ok, length(ncs) + length(raw_ncs)
end

function main()
    t0 = time_ns()
    cert_path = joinpath(@__DIR__, "c13b_ub_cert.json")
    raw_txt = read(cert_path, String)
    d = extract_cert_fields(raw_txt)
    verify_c13b(d; quiet=false)
    nc_ok, nc_tot = run_controls(d, raw_txt)
    ms = div(time_ns() - t0, 1000000)
    println("ENGINE2_SUMMARY: PASS=true, negative_controls=$(nc_ok)/$(nc_tot), elapsed_ms=$(ms)")
end

main()
