#!/usr/bin/env julia
#=
Engine 2 Pure-Stdlib Julia Independent Verifier for WR #59 (C_57c UB — Univalent Bloch Constant).

Hardened Referee-Grade Guarantees:
  - ZERO `@assert`, ZERO `Float64`/`Float32`/`Float16`, ZERO float literals, ZERO non-stdlib packages.
  - Built-in strict recursive-descent zero-float JSON parser (rejects any JSON float or duplicate key).
  - 256-bit MPFR `BigFloat` strict outward-rounded interval arithmetic (`Iv`, `CIv`) enforcing strict
    opposite-direction denominator discipline (NEVER computing denominators inside the outer rounding block!).
  - Exact rational-to-interval conversion using directed `BigFloat(num; rounding=RoundDown/RoundUp)` and
    opposite-direction denominator rounding.
  - Verifies exact de Casteljau arc disjointness, capacity integral J, trajectory error 2*sum(eps),
    final unconditional inequality rho^3*Delta*cap_ub/R^6 < target^3, exact gap-free quadtree cover,
    and 8 genuine end-to-end forged negative controls ALL REJECTED!
=#

setprecision(BigFloat, 256)

struct CertRejectError <: Exception
    msg::String
end

function require_cond(cond::Bool, msg::String)
    if !cond
        throw(CertRejectError(msg))
    end
end

# ==================== Strict Zero-Float Pure-Stdlib JSON Parser ====================
mutable struct JsonParser
    s::Vector{UInt8}
    pos::Int
end

function jp_skip_ws(p::JsonParser)
    n = length(p.s)
    while p.pos <= n
        b = p.s[p.pos]
        if b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d
            p.pos += 1
        else
            break
        end
    end
end

function jp_parse_string(p::JsonParser)::String
    require_cond(p.pos <= length(p.s) && p.s[p.pos] == 0x22, "JSON: expected quote")
    p.pos += 1
    out = UInt8[]
    n = length(p.s)
    while p.pos <= n
        b = p.s[p.pos]; p.pos += 1
        if b == 0x22
            return String(out)
        elseif b == 0x5c
            require_cond(p.pos <= n, "JSON: truncated escape")
            e = p.s[p.pos]; p.pos += 1
            if e == 0x22 || e == 0x5c || e == 0x2f
                push!(out, e)
            elseif e == 0x6e; push!(out, 0x0a)
            elseif e == 0x72; push!(out, 0x0d)
            elseif e == 0x74; push!(out, 0x09)
            else throw(CertRejectError("JSON: unsupported escape"))
            end
        else
            push!(out, b)
        end
    end
    throw(CertRejectError("JSON: unterminated string"))
end

function jp_parse_int(p::JsonParser)::BigInt
    start = p.pos; n = length(p.s)
    if p.pos <= n && p.s[p.pos] == 0x2d
        p.pos += 1
    end
    d0 = p.pos
    while p.pos <= n && (0x30 <= p.s[p.pos] <= 0x39)
        p.pos += 1
    end
    require_cond(p.pos > d0, "JSON: invalid integer")
    if p.pos <= n && (p.s[p.pos] == 0x2e || p.s[p.pos] == 0x65 || p.s[p.pos] == 0x45)
        throw(CertRejectError("JSON: forbidden floating-point number"))
    end
    return parse(BigInt, String(p.s[start:p.pos-1]))
end

function jp_parse_value(p::JsonParser)::Any
    jp_skip_ws(p)
    require_cond(p.pos <= length(p.s), "JSON: unexpected EOF")
    b = p.s[p.pos]
    if b == 0x7b
        p.pos += 1
        obj = Dict{String,Any}()
        jp_skip_ws(p)
        if p.pos <= length(p.s) && p.s[p.pos] == 0x7d
            p.pos += 1; return obj
        end
        while true
            jp_skip_ws(p)
            k = jp_parse_string(p)
            require_cond(!haskey(obj, k), "JSON: duplicate key '$k'")
            jp_skip_ws(p)
            require_cond(p.pos <= length(p.s) && p.s[p.pos] == 0x3a, "JSON: expected ':'")
            p.pos += 1
            obj[k] = jp_parse_value(p)
            jp_skip_ws(p)
            require_cond(p.pos <= length(p.s), "JSON: EOF in object")
            nb = p.s[p.pos]; p.pos += 1
            if nb == 0x7d; return obj
            elseif nb != 0x2c; throw(CertRejectError("JSON: expected ',' or '}'"))
            end
        end
    elseif b == 0x5b
        p.pos += 1
        arr = Any[]
        jp_skip_ws(p)
        if p.pos <= length(p.s) && p.s[p.pos] == 0x5d
            p.pos += 1; return arr
        end
        while true
            push!(arr, jp_parse_value(p))
            jp_skip_ws(p)
            require_cond(p.pos <= length(p.s), "JSON: EOF in array")
            nb = p.s[p.pos]; p.pos += 1
            if nb == 0x5d; return arr
            elseif nb != 0x2c; throw(CertRejectError("JSON: expected ',' or ']'"))
            end
        end
    elseif b == 0x22; return jp_parse_string(p)
    elseif b == 0x2d || (0x30 <= b <= 0x39); return jp_parse_int(p)
    elseif b == 0x74 && p.pos + 3 <= length(p.s) && String(p.s[p.pos:p.pos+3]) == "true"; p.pos += 4; return true
    elseif b == 0x66 && p.pos + 4 <= length(p.s) && String(p.s[p.pos:p.pos+4]) == "false"; p.pos += 5; return false
    elseif b == 0x6e && p.pos + 3 <= length(p.s) && String(p.s[p.pos:p.pos+3]) == "null"; p.pos += 4; return nothing
    else throw(CertRejectError("JSON: unexpected byte $(b)"))
    end
end

function parse_strict_json(raw::String)
    p = JsonParser(Vector{UInt8}(codeunits(raw)), 1)
    val = jp_parse_value(p)
    jp_skip_ws(p)
    require_cond(p.pos > length(p.s), "JSON: trailing data")
    return val
end

function check_exact_keys(obj, expected::Set{String}, label::String)
    require_cond(obj isa Dict{String,Any}, "$label: must be JSON object")
    require_cond(Set{String}(keys(obj)) == expected, "$label: key mismatch")
end

function as_bigint(x, label::String)::BigInt
    require_cond(x isa BigInt, "$label: expected exact integer")
    return x::BigInt
end

function as_int(x, label::String)::Int
    bx = as_bigint(x, label)
    require_cond(typemin(Int) <= bx <= typemax(Int), "$label: integer overflow")
    return Int(bx)
end

function parse_rat(x, label::String)::Rational{BigInt}
    require_cond(x isa String, "$label: expected fraction string")
    parts = split(x::String, "/")
    require_cond(length(parts) == 2, "$label: malformed fraction")
    num = try parse(BigInt, parts[1]) catch; throw(CertRejectError("$label: bad numerator")) end
    den = try parse(BigInt, parts[2]) catch; throw(CertRejectError("$label: bad denominator")) end
    require_cond(den > 0, "$label: denominator must be > 0")
    return num // den
end

# ==================== 256-Bit MPFR Outward Interval Arithmetic ====================
# Strict Opposite-Direction Rounding Discipline:
# Every division / rational conversion bounds numerator & denominator in OPPOSITE rounding modes first!
struct Iv
    lo::BigFloat
    hi::BigFloat
end

function iv_int(n::Integer)::Iv
    lo = setrounding(BigFloat, RoundDown) do; BigFloat(n) end
    hi = setrounding(BigFloat, RoundUp) do; BigFloat(n) end
    return Iv(lo, hi)
end

function iv_rat(r::Rational{BigInt})::Iv
    num = numerator(r)
    den = denominator(r)
    require_cond(den > 0, "iv_rat: non-positive denominator")
    n_lo = setrounding(BigFloat, RoundDown) do; BigFloat(num) end
    n_hi = setrounding(BigFloat, RoundUp) do; BigFloat(num) end
    d_lo = setrounding(BigFloat, RoundDown) do; BigFloat(den) end
    d_hi = setrounding(BigFloat, RoundUp) do; BigFloat(den) end
    if num >= 0
        lo = setrounding(BigFloat, RoundDown) do; n_lo / d_hi end
        hi = setrounding(BigFloat, RoundUp) do; n_hi / d_lo end
    else
        lo = setrounding(BigFloat, RoundDown) do; n_lo / d_lo end
        hi = setrounding(BigFloat, RoundUp) do; n_hi / d_hi end
    end
    return Iv(lo, hi)
end

function iv_add(a::Iv, b::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do; a.lo + b.lo end
    hi = setrounding(BigFloat, RoundUp) do; a.hi + b.hi end
    return Iv(lo, hi)
end

function iv_sub(a::Iv, b::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do; a.lo - b.hi end
    hi = setrounding(BigFloat, RoundUp) do; a.hi - b.lo end
    return Iv(lo, hi)
end

iv_neg(a::Iv)::Iv = Iv(-a.hi, -a.lo)

function iv_mul(a::Iv, b::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do
        min(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    end
    hi = setrounding(BigFloat, RoundUp) do
        max(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    end
    return Iv(lo, hi)
end

function iv_sq(a::Iv)::Iv
    if a.lo >= 0
        lo = setrounding(BigFloat, RoundDown) do; a.lo * a.lo end
        hi = setrounding(BigFloat, RoundUp) do; a.hi * a.hi end
        return Iv(lo, hi)
    elseif a.hi <= 0
        lo = setrounding(BigFloat, RoundDown) do; a.hi * a.hi end
        hi = setrounding(BigFloat, RoundUp) do; a.lo * a.lo end
        return Iv(lo, hi)
    else
        m = max(-a.lo, a.hi)
        hi = setrounding(BigFloat, RoundUp) do; m * m end
        return Iv(BigFloat(0), hi)
    end
end

function iv_div(a::Iv, b::Iv)::Iv
    require_cond(b.lo > 0 || b.hi < 0, "iv_div: denominator contains zero")
    lo = setrounding(BigFloat, RoundDown) do
        min(a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi)
    end
    hi = setrounding(BigFloat, RoundUp) do
        max(a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi)
    end
    return Iv(lo, hi)
end

function iv_abs(a::Iv)::Iv
    if a.lo >= 0; return a
    elseif a.hi <= 0; return Iv(-a.hi, -a.lo)
    else return Iv(BigFloat(0), max(-a.lo, a.hi))
    end
end

function iv_sqrt(a::Iv)::Iv
    require_cond(a.lo >= 0, "iv_sqrt: negative argument")
    lo = setrounding(BigFloat, RoundDown) do; sqrt(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; sqrt(a.hi) end
    return Iv(lo, hi)
end

function iv_exp(a::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do; exp(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; exp(a.hi) end
    return Iv(lo, hi)
end

function iv_cbrt(a::Iv)::Iv
    lo = setrounding(BigFloat, RoundDown) do; cbrt(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; cbrt(a.hi) end
    return Iv(lo, hi)
end

function iv_atan2_pt(y::BigFloat, x::BigFloat)::Iv
    lo = setrounding(BigFloat, RoundDown) do; atan(y, x) end
    hi = setrounding(BigFloat, RoundUp) do; atan(y, x) end
    return Iv(lo, hi)
end

function iv_sin_cos(a::Iv)
    # Tight outward enclosure via midpoint evaluation + Lipschitz |sin'|,|cos'| <= 1!
    mid = setrounding(BigFloat, RoundNearest) do; (a.lo + a.hi) / BigInt(2) end
    rad = setrounding(BigFloat, RoundUp) do; max(a.hi - mid, mid - a.lo) end
    s_lo = setrounding(BigFloat, RoundDown) do; sin(mid) - rad end
    s_hi = setrounding(BigFloat, RoundUp) do; sin(mid) + rad end
    c_lo = setrounding(BigFloat, RoundDown) do; cos(mid) - rad end
    c_hi = setrounding(BigFloat, RoundUp) do; cos(mid) + rad end
    return Iv(max(BigFloat(-1), s_lo), min(BigFloat(1), s_hi)), Iv(max(BigFloat(-1), c_lo), min(BigFloat(1), c_hi))
end

# ==================== Complex 256-Bit Outward Interval Arithmetic ====================
struct CIv
    re::Iv
    im::Iv
end

civ_add(a::CIv, b::CIv)::CIv = CIv(iv_add(a.re, b.re), iv_add(a.im, b.im))
civ_sub(a::CIv, b::CIv)::CIv = CIv(iv_sub(a.re, b.re), iv_sub(a.im, b.im))
civ_mul(a::CIv, b::CIv)::CIv = CIv(iv_sub(iv_mul(a.re, b.re), iv_mul(a.im, b.im)), iv_add(iv_mul(a.re, b.im), iv_mul(a.im, b.re)))
civ_sq(a::CIv)::CIv = CIv(iv_sub(iv_sq(a.re), iv_sq(a.im)), iv_mul(iv_int(2), iv_mul(a.re, a.im)))
civ_abs2(a::CIv)::Iv = iv_add(iv_sq(a.re), iv_sq(a.im))

function civ_div(a::CIv, b::CIv)::CIv
    d = civ_abs2(b)
    require_cond(d.lo > 0, "civ_div: denominator contains zero")
    re_n = iv_add(iv_mul(a.re, b.re), iv_mul(a.im, b.im))
    im_n = iv_sub(iv_mul(a.im, b.re), iv_mul(a.re, b.im))
    return CIv(iv_div(re_n, d), iv_div(im_n, d))
end

function civ_sqrt_principal(z::CIv)::CIv
    r = iv_sqrt(civ_abs2(z))
    half = iv_rat(BigInt(1) // BigInt(2))
    two = iv_int(2)
    if z.re.lo > 0
        u = iv_sqrt(iv_mul(half, iv_add(r, z.re)))
        v = iv_div(z.im, iv_mul(two, u))
        return CIv(u, v)
    elseif z.im.lo > 0
        v = iv_sqrt(iv_mul(half, iv_sub(r, z.re)))
        u = iv_div(z.im, iv_mul(two, v))
        return CIv(u, v)
    elseif z.im.hi < 0
        v = iv_neg(iv_sqrt(iv_mul(half, iv_sub(r, z.re))))
        u = iv_div(z.im, iv_mul(two, v))
        return CIv(u, v)
    else
        throw(CertRejectError("civ_sqrt_principal: straddles non-positive real axis"))
    end
end

function civ_cbrt_point(z::CIv)::CIv
    r2 = civ_abs2(z)
    require_cond(r2.lo > 0, "civ_cbrt: zero argument")
    r_iv = iv_cbrt(iv_sqrt(r2))
    require_cond(z.re.lo > 0 || z.im.lo > 0 || z.im.hi < 0, "civ_cbrt: straddles negative real axis")
    corners = ((z.im.lo, z.re.lo), (z.im.lo, z.re.hi), (z.im.hi, z.re.lo), (z.im.hi, z.re.hi))
    th_lo = iv_atan2_pt(corners[1][1], corners[1][2]).lo
    th_hi = iv_atan2_pt(corners[1][1], corners[1][2]).hi
    for k in 2:4
        at = iv_atan2_pt(corners[k][1], corners[k][2])
        if at.lo < th_lo; th_lo = at.lo; end
        if at.hi > th_hi; th_hi = at.hi; end
    end
    th3 = iv_div(Iv(th_lo, th_hi), iv_int(3))
    s_iv, c_iv = iv_sin_cos(th3)
    return CIv(iv_mul(r_iv, c_iv), iv_mul(r_iv, s_iv))
end

# ==================== Bernstein Evaluation & Exact Disjointness ====================
function decasteljau_iv(coefs::Vector{Iv}, t_iv::Iv)::Iv
    om = iv_sub(iv_int(1), t_iv)
    b = copy(coefs)
    n = length(b)
    for k in 1:(n - 1)
        for i in 1:(n - k)
            b[i] = iv_add(iv_mul(b[i], om), iv_mul(b[i + 1], t_iv))
        end
    end
    return b[1]
end

function decasteljau_subdivide_exact(coefs::Vector{Rational{BigInt}})
    n = length(coefs)
    cur = copy(coefs)
    left = Rational{BigInt}[cur[1]]
    right = Rational{BigInt}[cur[end]]
    half = BigInt(1) // BigInt(2)
    for k in 1:(n - 1)
        nxt = Vector{Rational{BigInt}}(undef, n - k)
        for i in 1:(n - k)
            nxt[i] = (cur[i] + cur[i + 1]) * half
        end
        cur = nxt
        push!(left, cur[1])
        push!(right, cur[end])
    end
    reverse!(right)
    return left, right
end

function disjoint_pair_exact(Xi::Vector{Rational{BigInt}}, yi::Rational{BigInt}, t0::Rational{BigInt}, t1::Rational{BigInt},
                             Xj::Vector{Rational{BigInt}}, yj::Rational{BigInt}, s0::Rational{BigInt}, s1::Rational{BigInt}, dep::Int)::Bool
    if maximum(Xi) < minimum(Xj) || maximum(Xj) < minimum(Xi)
        return true
    end
    if yi * t1 < yj * s0 || yj * s1 < yi * t0
        return true
    end
    require_cond(dep < 24, "Bernstein disjointness exceeded max depth")
    half = BigInt(1) // BigInt(2)
    if (t1 - t0) * yi >= (s1 - s0) * yj
        Xl, Xr = decasteljau_subdivide_exact(Xi)
        tm = (t0 + t1) * half
        return disjoint_pair_exact(Xl, yi, t0, tm, Xj, yj, s0, s1, dep + 1) &&
               disjoint_pair_exact(Xr, yi, tm, t1, Xj, yj, s0, s1, dep + 1)
    else
        Xl, Xr = decasteljau_subdivide_exact(Xj)
        sm = (s0 + s1) * half
        return disjoint_pair_exact(Xi, yi, t0, t1, Xl, yj, s0, sm, dep + 1) &&
               disjoint_pair_exact(Xi, yi, t0, t1, Xr, yj, sm, s1, dep + 1)
    end
end

function verify_arcs_disjoint_exact(arcs_X::Vector{Vector{Rational{BigInt}}}, arcs_y::Vector{Rational{BigInt}})
    n_arcs = length(arcs_X)
    require_cond(n_arcs >= 1, "Must have >= 1 arc")
    zero_r = BigInt(0) // BigInt(1)
    one_r = BigInt(1) // BigInt(1)
    bases = Rational{BigInt}[]
    for j in 1:n_arcs
        require_cond(arcs_y[j] > zero_r, "arc $j: y <= 0")
        b_j = arcs_X[j][1]
        require_cond(zero_r < b_j < one_r, "arc $j: base outside (0,1)")
        require_cond(minimum(arcs_X[j]) > zero_r && maximum(arcs_X[j]) < one_r, "arc $j: control polygon leaves (0,1)")
        push!(bases, b_j)
    end
    for i in 1:n_arcs, j in (i + 1):n_arcs
        require_cond(bases[i] != bases[j], "duplicate arc base $i and $j")
        require_cond(disjoint_pair_exact(arcs_X[i], arcs_y[i], zero_r, one_r, arcs_X[j], arcs_y[j], zero_r, one_r, 0),
                     "arcs $i and $j failed disjointness")
    end
end

# ==================== Capacity Integral J & Arc Error eps_j (Order-5 Power Series Taylor Models) ====================
function rps_add(a::Vector{Iv}, b::Vector{Iv})::Vector{Iv}
    return [iv_add(a[i], b[i]) for i in 1:length(a)]
end
function rps_sub(a::Vector{Iv}, b::Vector{Iv})::Vector{Iv}
    return [iv_sub(a[i], b[i]) for i in 1:length(a)]
end
function rps_mul(a::Vector{Iv}, b::Vector{Iv})::Vector{Iv}
    n = length(a)
    out = [iv_int(0) for _ in 1:n]
    for i in 1:n, j in 1:(n - i + 1)
        out[i + j - 1] = iv_add(out[i + j - 1], iv_mul(a[i], b[j]))
    end
    return out
end
function rps_div(a::Vector{Iv}, b::Vector{Iv})::Vector{Iv}
    n = length(a)
    q = [iv_int(0) for _ in 1:n]
    b0 = b[1]
    for k in 1:n
        acc = a[k]
        for j in 2:k
            acc = iv_sub(acc, iv_mul(q[k - j + 1], b[j]))
        end
        q[k] = iv_div(acc, b0)
    end
    return q
end
function rps_sqrt(a::Vector{Iv})::Vector{Iv}
    n = length(a)
    r = [iv_int(0) for _ in 1:n]
    r[1] = iv_sqrt(a[1])
    two_r0 = iv_mul(iv_int(2), r[1])
    for k in 2:n
        acc = a[k]
        for j in 2:(k - 1)
            acc = iv_sub(acc, iv_mul(r[j], r[k - j + 1]))
        end
        r[k] = iv_div(acc, two_r0)
    end
    return r
end

function poly_mul_iv(p::Vector{Iv}, q::Vector{Iv})::Vector{Iv}
    out = [iv_int(0) for _ in 1:(length(p) + length(q) - 1)]
    for i in 1:length(p), j in 1:length(q)
        out[i + j - 1] = iv_add(out[i + j - 1], iv_mul(p[i], q[j]))
    end
    return out
end

function certify_J_lower(b_ivs::Vector{Iv}, x_ivs::Vector{Iv}, y_ivs::Vector{Iv})::Iv
    one_iv = iv_int(1); zero_iv = iv_int(0)
    P_poly = [one_iv]; A_poly = [one_iv]
    a2_list = Iv[]
    for j in 1:length(b_ivs)
        P_poly = poly_mul_iv(P_poly, [one_iv, iv_neg(b_ivs[j])])
        a2 = iv_add(iv_sq(x_ivs[j]), iv_sq(y_ivs[j]))
        push!(a2_list, a2)
        A_poly = poly_mul_iv(A_poly, [one_iv, iv_mul(iv_int(-2), x_ivs[j]), a2])
    end
    P2 = poly_mul_iv(P_poly, P_poly)
    Q_poly = [iv_sub(P2[k], A_poly[k]) for k in 2:length(P2)]
    K = 5
    one_ps = vcat([one_iv], [zero_iv for _ in 2:K])
    two_ps = vcat([iv_int(2)], [zero_iv for _ in 2:K])
    quarter_bf = iv_rat(BigInt(1) // BigInt(4)).hi

    function eval_f_rps(u_iv::Iv)::Vector{Iv}
        u2_ps = [iv_sq(u_iv), iv_mul(iv_int(2), u_iv), one_iv, zero_iv, zero_iv]
        s_ps = [iv_sub(one_iv, u2_ps[1]), iv_mul(iv_int(-2), u_iv), iv_int(-1), zero_iv, zero_iv]
        if s_ps[1].lo > quarter_bf
            ratio_ps = one_ps
            for j in 1:length(b_ivs)
                bj = b_ivs[j]; xj = x_ivs[j]; yj = y_ivs[j]
                omb = iv_sub(one_iv, bj); omx = iv_sub(one_iv, xj)
                p_j = [iv_add(omb, iv_mul(bj, u2_ps[1])), iv_mul(bj, u2_ps[2]), bj, zero_iv, zero_iv]
                mx_j = [iv_add(omx, iv_mul(xj, u2_ps[1])), iv_mul(xj, u2_ps[2]), xj, zero_iv, zero_iv]
                ys_j = [iv_mul(yj, s_ps[1]), iv_mul(yj, s_ps[2]), iv_neg(yj), zero_iv, zero_iv]
                a_j = rps_add(rps_mul(mx_j, mx_j), rps_mul(ys_j, ys_j))
                require_cond(p_j[1].lo > 0 && a_j[1].lo > 0, "J integrand non-positive")
                ratio_ps = rps_mul(ratio_ps, rps_div(p_j, rps_sqrt(a_j)))
            end
            return rps_div(rps_mul(two_ps, rps_sub(ratio_ps, one_ps)), s_ps)
        end
        P_ps = one_ps; A_ps = one_ps
        for j in 1:length(b_ivs)
            bj = b_ivs[j]; xj = x_ivs[j]; yj = y_ivs[j]
            p_j = vcat([iv_sub(one_iv, iv_mul(bj, s_ps[1]))], [iv_mul(iv_neg(bj), s_ps[k]) for k in 2:K])
            mx_j = vcat([iv_sub(one_iv, iv_mul(xj, s_ps[1]))], [iv_mul(iv_neg(xj), s_ps[k]) for k in 2:K])
            ys_j = [iv_mul(yj, s_ps[k]) for k in 1:K]
            a_j = rps_add(rps_mul(mx_j, mx_j), rps_mul(ys_j, ys_j))
            P_ps = rps_mul(P_ps, p_j); A_ps = rps_mul(A_ps, a_j)
        end
        require_cond(P_ps[1].lo > 0 && A_ps[1].lo > 0, "J integrand non-positive near s=0")
        sA_ps = rps_sqrt(A_ps)
        Q_ps = vcat([Q_poly[end]], [zero_iv for _ in 2:K])
        for k in (length(Q_poly) - 1):-1:1
            Q_ps = rps_add(rps_mul(Q_ps, s_ps), vcat([Q_poly[k]], [zero_iv for _ in 2:K]))
        end
        return rps_div(rps_mul(two_ps, Q_ps), rps_mul(sA_ps, rps_add(P_ps, sA_ps)))
    end

    # Uniform exact partition of [0, 1] into N_P = 512 panels (dx = 1/512 -> width < 3e-10!)
    N_P = 512
    w0 = iv_rat(BigInt(1) // BigInt(N_P))
    w2 = iv_rat(BigInt(1) // (BigInt(12) * BigInt(N_P)^3))
    w4 = iv_rat(BigInt(1) // (BigInt(80) * BigInt(N_P)^5))
    tot = zero_iv
    half_r = BigInt(1) // BigInt(2)
    for idx in 0:(N_P - 1)
        u0 = BigInt(idx) // BigInt(N_P)
        u1 = BigInt(idx + 1) // BigInt(N_P)
        um = (u0 + u1) * half_r
        u_iv = Iv(iv_rat(u0).lo, iv_rat(u1).hi)
        cm = eval_f_rps(iv_rat(um))
        cb = eval_f_rps(u_iv)
        tot = iv_add(tot, iv_add(iv_add(iv_mul(w0, cm[1]), iv_mul(w2, cm[3])), iv_mul(w4, cb[5])))
    end
    return tot
end

function cps_add(a::Vector{CIv}, b::Vector{CIv})::Vector{CIv}
    return [civ_add(a[i], b[i]) for i in 1:length(a)]
end
function cps_sub(a::Vector{CIv}, b::Vector{CIv})::Vector{CIv}
    return [civ_sub(a[i], b[i]) for i in 1:length(a)]
end
function cps_mul(a::Vector{CIv}, b::Vector{CIv})::Vector{CIv}
    n = length(a)
    zc = CIv(iv_int(0), iv_int(0))
    out = [zc for _ in 1:n]
    for i in 1:n, j in 1:(n - i + 1)
        out[i + j - 1] = civ_add(out[i + j - 1], civ_mul(a[i], b[j]))
    end
    return out
end
cps_sq(a::Vector{CIv}) = cps_mul(a, a)
function cps_div(a::Vector{CIv}, b::Vector{CIv})::Vector{CIv}
    n = length(a)
    zc = CIv(iv_int(0), iv_int(0))
    q = [zc for _ in 1:n]
    b0 = b[1]
    for k in 1:n
        acc = a[k]
        for j in 2:k
            acc = civ_sub(acc, civ_mul(q[k - j + 1], b[j]))
        end
        q[k] = civ_div(acc, b0)
    end
    return q
end
function cps_sqrt(a::Vector{CIv})::Vector{CIv}
    n = length(a)
    zc = CIv(iv_int(0), iv_int(0))
    r = [zc for _ in 1:n]
    r[1] = civ_sqrt_principal(a[1])
    two_r0 = civ_mul(CIv(iv_int(2), iv_int(0)), r[1])
    for k in 2:n
        acc = a[k]
        for j in 2:(k - 1)
            acc = civ_sub(acc, civ_mul(r[j], r[k - j + 1]))
        end
        r[k] = civ_div(acc, two_r0)
    end
    return r
end

function precompute_bern_derivs(coefs_fr::Vector{Rational{BigInt}}, K::Int)::Vector{Vector{Iv}}
    out = Vector{Vector{Iv}}()
    push!(out, [iv_rat(c) for c in coefs_fr])
    cur = copy(coefs_fr)
    for r in 1:K
        d = length(cur) - 1
        if d <= 0
            cur = [BigInt(0) // BigInt(1)]
        else
            scale = BigInt(d) // BigInt(r)
            cur = [(cur[i + 1] - cur[i]) * scale for i in 1:d]
        end
        push!(out, [iv_rat(c) for c in cur])
    end
    return out
end

function bern_taylor_in_s(deriv_polys::Vector{Vector{Iv}}, t_iv::Iv, dt_ps::Vector{Iv}, K::Int)::Vector{Iv}
    tm = setrounding(BigFloat, RoundNearest) do; (t_iv.lo + t_iv.hi) / BigInt(2) end
    ht = setrounding(BigFloat, RoundUp) do; max(t_iv.hi - tm, tm - t_iv.lo) end
    tm_iv = Iv(tm, tm)
    ht_iv = Iv(BigFloat(0), ht)
    b_t = Vector{Iv}(undef, K)
    for r in 1:K
        vm = decasteljau_iv(deriv_polys[r], tm_iv)
        if ht > 0
            nxt_p = deriv_polys[r + 1]
            m_abs = maximum(max(abs(c.lo), abs(c.hi)) for c in nxt_p)
            rad = iv_mul(iv_mul(iv_int(r), Iv(BigFloat(0), m_abs)), ht_iv).hi
            lo = setrounding(BigFloat, RoundDown) do; vm.lo - rad end
            hi = setrounding(BigFloat, RoundUp) do; vm.hi + rad end
            b_t[r] = Iv(lo, hi)
        else
            b_t[r] = vm
        end
    end
    zero_iv = iv_int(0); one_iv = iv_int(1)
    res = vcat([b_t[1]], [zero_iv for _ in 2:K])
    p_pow = vcat([one_iv], [zero_iv for _ in 2:K])
    for r in 2:K
        p_pow = rps_mul(p_pow, dt_ps)
        br = b_t[r]
        for k in r:K
            res[k] = iv_add(res[k], iv_mul(br, p_pow[k]))
        end
    end
    return res
end

function certify_eps_upper(arcs_X::Vector{Vector{Rational{BigInt}}}, arcs_y::Vector{Rational{BigInt}})::Iv
    K = 5
    n_arcs = length(arcs_X)
    deg = length(arcs_X[1]) - 1
    b_ivs = [iv_rat(X[1]) for X in arcs_X]
    a_civs = [CIv(iv_rat(X[end]), iv_rat(y)) for (X, y) in zip(arcs_X, arcs_y)]
    ac_civs = [CIv(iv_rat(X[end]), iv_neg(iv_rat(y))) for (X, y) in zip(arcs_X, arcs_y)]
    zero_iv = iv_int(0); one_iv = iv_int(1)
    zc = CIv(zero_iv, zero_iv)
    one_cps = vcat([CIv(one_iv, zero_iv)], [zc for _ in 2:K])
    four_cps = vcat([CIv(iv_int(4), zero_iv)], [zc for _ in 2:K])
    const_cps(c::CIv) = vcat([c], [zc for _ in 2:K])
    half_r = BigInt(1) // BigInt(2)

    N_INIT = 64
    tol_rem = iv_rat(BigInt(1) // (BigInt(5) * BigInt(10) ^ 10)).lo
    MAX_DEPTH = 10

    total_eps = zero_iv
    for j in 1:n_arcs
        X_fr = arcs_X[j]; y_fr = arcs_y[j]
        y_iv = iv_rat(y_fr)
        Mx_fr = [(X_fr[k + 1] - X_fr[1]) * (BigInt(deg) // BigInt(k)) for k in 1:deg]
        Lx_fr = [(X_fr[deg + 1] - X_fr[k]) * (BigInt(deg) // BigInt(deg - k + 1)) for k in 1:deg]
        dX_fr = [(X_fr[k + 1] - X_fr[k]) * BigInt(deg) for k in 1:deg]

        X_der = precompute_bern_derivs(X_fr, K)
        M_der = precompute_bern_derivs(Mx_fr, K)
        L_der = precompute_bern_derivs(Lx_fr, K)
        dX_der = precompute_bern_derivs(dX_fr, K)

        function eval_psi_cps(s_iv::Iv)::Vector{CIv}
            t_v = iv_sub(one_iv, iv_sq(s_iv))
            dt_ps = [zero_iv, iv_mul(iv_int(-2), s_iv), iv_int(-1), zero_iv, zero_iv]
            t_ps = [t_v, dt_ps[2], dt_ps[3], zero_iv, zero_iv]
            zx_ps = bern_taylor_in_s(X_der, t_v, dt_ps, K)
            mx_ps = bern_taylor_in_s(M_der, t_v, dt_ps, K)
            lx_ps = bern_taylor_in_s(L_der, t_v, dt_ps, K)
            dx_ps = bern_taylor_in_s(dX_der, t_v, dt_ps, K)

            zv = [CIv(zx_ps[k], iv_mul(y_iv, t_ps[k])) for k in 1:K]
            Mv = vcat([CIv(mx_ps[1], y_iv)], [CIv(mx_ps[k], zero_iv) for k in 2:K])
            Lv = vcat([CIv(lx_ps[1], y_iv)], [CIv(lx_ps[k], zero_iv) for k in 2:K])
            dzv = vcat([CIv(dx_ps[1], y_iv)], [CIv(dx_ps[k], zero_iv) for k in 2:K])

            q_cps = cps_div(
                cps_mul(four_cps, cps_mul(cps_sq(Mv), cps_sq(dzv))),
                cps_mul(cps_mul(zv, cps_sub(zv, one_cps)), cps_mul(Lv, cps_sub(zv, const_cps(ac_civs[j])))),
            )
            for k in 1:n_arcs
                k == j && continue
                zb = cps_sub(zv, const_cps(CIv(b_ivs[k], zero_iv)))
                r1 = cps_div(zb, cps_sub(zv, const_cps(a_civs[k])))
                r2 = cps_div(zb, cps_sub(zv, const_cps(ac_civs[k])))
                q_cps = cps_mul(q_cps, cps_mul(r1, r2))
            end
            rt = cps_sqrt(q_cps)
            t_cps = [CIv(t_ps[k], zero_iv) for k in 1:K]
            return cps_mul(t_cps, rt)
        end

        stack = Tuple{Rational{BigInt},Rational{BigInt},Int}[]
        for idx in (N_INIT - 1):-1:0
            push!(stack, (BigInt(idx) // BigInt(N_INIT), BigInt(idx + 1) // BigInt(N_INIT), 0))
        end
        arc_acc = zero_iv
        while !isempty(stack)
            s0, s1, depth = pop!(stack)
            dx_fr = s1 - s0
            sm = (s0 + s1) * half_r
            h_iv = iv_rat(dx_fr * half_r)
            dx_iv = iv_rat(dx_fr)
            h_pows = Iv[one_iv]
            for _ in 2:K
                push!(h_pows, iv_mul(h_pows[end], h_iv))
            end
            s_iv = Iv(iv_rat(s0).lo, iv_rat(s1).hi)
            cm = eval_psi_cps(iv_rat(sm))
            cb = eval_psi_cps(s_iv)
            core = zero_iv
            for r in 1:(K - 1)
                core = iv_add(core, iv_mul(iv_abs(cm[r].im), h_pows[r]))
            end
            rem = iv_mul(iv_abs(cb[K].im), h_pows[K])
            contrib_rem = iv_mul(dx_iv, rem)
            if contrib_rem.hi > tol_rem && depth < MAX_DEPTH
                push!(stack, (sm, s1, depth + 1))
                push!(stack, (s0, sm, depth + 1))
            else
                arc_acc = iv_add(arc_acc, iv_mul(dx_iv, iv_add(core, rem)))
            end
        end
        total_eps = iv_add(total_eps, arc_acc)
    end
    return total_eps
end

# ==================== Exact Gap-Free Pre-Order Quadtree Cover ====================
function verify_cover_tree(cert, R_fr::Rational{BigInt}, rho_fr::Rational{BigInt},
                           arcs_X_iv::Vector{Vector{Iv}}, arcs_y_iv::Vector{Iv})
    L_fr = parse_rat(cert["cover_root_L"], "cover_root_L")
    require_cond(L_fr >= R_fr - rho_fr, "cover_root_L < R - rho")
    tokens = cert["cover_tree"]
    require_cond(tokens isa Vector{Any} && !isempty(tokens), "cover_tree empty")

    R_iv = iv_rat(R_fr)
    rho_iv = iv_rat(rho_fr)
    rho2_lo = iv_sq(rho_iv).lo
    R6_iv = iv_sq(iv_mul(R_iv, iv_sq(R_iv)))
    R6p1_iv = iv_add(R6_iv, iv_int(1))
    four_R6_iv = iv_mul(iv_int(4), R6_iv)
    Dl_iv = iv_add(iv_mul(iv_rat(BigInt(9) // BigInt(8)), R6_iv), iv_int(9))
    half_iv = iv_rat(BigInt(1) // BigInt(2))
    sq3_iv = iv_sqrt(iv_int(3))
    hsq3_iv = iv_mul(half_iv, sq3_iv)
    rot30 = CIv(hsq3_iv, half_iv)
    om_c = CIv(iv_neg(half_iv), hsq3_iv)
    zero_iv = iv_int(0)
    n_arcs = length(arcs_X_iv)

    # Exact rational upper bound on sqrt(3) matching Engine 1: 17320508075688773 / 10^16 (sq3_hi^2 > 3!)
    sq3_hi = BigInt(17320508075688773) // (BigInt(10) ^ 16)
    require_cond(sq3_hi * sq3_hi > BigInt(3), "sq3_hi soundness")

    segs_iv = (
        (iv_int(1), zero_iv, BigInt(1) // BigInt(1)),
        (half_iv, hsq3_iv, BigInt(2) // BigInt(1)),
        (iv_neg(half_iv), hsq3_iv, BigInt(1) // BigInt(1)),
        (iv_int(-1), zero_iv, BigInt(2) // BigInt(1)),
        (iv_neg(half_iv), iv_neg(hsq3_iv), BigInt(1) // BigInt(1)),
        (half_iv, iv_neg(hsq3_iv), BigInt(2) // BigInt(1)),
    )
    R_minus_rho_sq = (R_fr - rho_fr) * (R_fr - rho_fr)
    require_cond(R_fr > rho_fr, "R <= rho")
    zero_r = BigInt(0) // BigInt(1)
    one_r = BigInt(1) // BigInt(1)
    half_r = BigInt(1) // BigInt(2)

    function clipped_poly(x0::Rational{BigInt}, y0::Rational{BigInt}, x1::Rational{BigInt}, y1::Rational{BigInt})
        if y1 <= sq3_hi * x0
            return Tuple{Rational{BigInt},Rational{BigInt}}[(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
        end
        if y0 >= sq3_hi * x1
            return Tuple{Rational{BigInt},Rational{BigInt}}[]
        end
        poly = ((x0, y0), (x1, y0), (x1, y1), (x0, y1))
        out = Tuple{Rational{BigInt},Rational{BigInt}}[]
        for i in 1:4
            ax, ay = poly[i]
            bx, by = poly[i == 4 ? 1 : i + 1]
            fa = ay - sq3_hi * ax
            fb = by - sq3_hi * bx
            if fa <= zero_r
                push!(out, (ax, ay))
            end
            if (fa < zero_r && fb > zero_r) || (fa > zero_r && fb < zero_r)
                t = fa // (fa - fb)
                push!(out, (ax + t * (bx - ax), ay + t * (by - ay)))
            end
        end
        return out
    end

    tol_cbrt = iv_rat(BigInt(1) // (BigInt(1) << 50)).hi

    function invphi_arc_point(aj::Int, cj::Int, t_fr::Rational{BigInt})::CIv
        require_cond(0 <= aj < n_arcs && (cj == 0 || cj == 1 || cj == 2), "cover P: bad arc/conj index")
        require_cond(zero_r <= t_fr <= one_r, "cover P: tau out of [0,1]")
        t_iv = iv_rat(t_fr)
        zv = CIv(decasteljau_iv(arcs_X_iv[aj + 1], t_iv), iv_mul(arcs_y_iv[aj + 1], t_iv))
        A_c = CIv(iv_sub(R6p1_iv, iv_mul(zv.re, Dl_iv)), iv_neg(iv_mul(zv.im, Dl_iv)))
        disc = civ_sub(civ_sq(A_c), CIv(four_R6_iv, zero_iv))
        sd = civ_sqrt_principal(disc)
        t1 = CIv(iv_mul(half_iv, iv_add(A_c.re, sd.re)), iv_mul(half_iv, iv_add(A_c.im, sd.im)))
        t2 = CIv(iv_mul(half_iv, iv_sub(A_c.re, sd.re)), iv_mul(half_iv, iv_sub(A_c.im, sd.im)))
        a1 = civ_abs2(t1); a2 = civ_abs2(t2)
        tv = if a1.hi < a2.lo
            t1
        elseif a2.hi < a1.lo
            t2
        elseif t1.im.lo >= 0
            t1
        elseif t2.im.lo >= 0
            t2
        else
            throw(CertRejectError("cover P: ambiguous preimage root"))
        end
        minus_i_tv = CIv(tv.im, iv_neg(tv.re))
        w0 = civ_mul(civ_cbrt_point(minus_i_tv), rot30)
        w0_3 = civ_mul(w0, civ_sq(w0))
        require_cond(iv_abs(iv_sub(w0_3.re, tv.re)).hi < tol_cbrt && iv_abs(iv_sub(w0_3.im, tv.im)).hi < tol_cbrt,
                     "cover P: cube-root consistency failed")
        if cj == 0
            return w0
        end
        w1 = CIv(w0.re, iv_neg(w0.im))
        return (cj == 1) ? w1 : civ_mul(om_c, w1)
    end

    stack = Tuple{Rational{BigInt},Rational{BigInt},Rational{BigInt},Rational{BigInt}}[(zero_r, zero_r, L_fr, L_fr)]
    pos = 1
    splits = 0
    cntO = 0; cntC = 0; cntP = 0; cntG = 0

    while !isempty(stack)
        require_cond(pos <= length(tokens), "cover_tree: truncated token stream")
        x0, y0, x1, y1 = pop!(stack)
        tok = tokens[pos]; pos += 1
        require_cond(tok isa Vector{Any} && !isempty(tok) && tok[1] isa String, "cover_tree: bad token")
        tag = tok[1]::String
        if tag == "S"
            require_cond(length(tok) == 2, "cover_tree: bad S token")
            ax = as_int(tok[2], "S.axis")
            require_cond(ax == 0 || ax == 1, "cover_tree: bad S axis")
            splits += 1
            if ax == 0
                xm = (x0 + x1) * half_r
                push!(stack, (xm, y0, x1, y1))
                push!(stack, (x0, y0, xm, y1))
            else
                ym = (y0 + y1) * half_r
                push!(stack, (x0, ym, x1, y1))
                push!(stack, (x0, y0, x1, ym))
            end
        elseif tag == "O"
            require_cond(length(tok) == 1, "cover_tree: bad O token")
            poly = clipped_poly(x0, y0, x1, y1)
            require_cond(y1 <= zero_r || isempty(poly), "cover_tree: O leaf intersects fundamental sector")
            cntO += 1
        elseif tag == "C"
            require_cond(length(tok) == 1, "cover_tree: bad C token")
            require_cond(x0 >= zero_r && y0 >= zero_r && (x0 * x0 + y0 * y0 >= R_minus_rho_sq), "cover_tree: C leaf enters inner disk")
            cntC += 1
        elseif tag == "P"
            require_cond(length(tok) == 5, "cover_tree: bad P token")
            aj = as_int(tok[2], "P.aj"); cj = as_int(tok[3], "P.cj")
            tn = as_bigint(tok[4], "P.tn"); td = as_bigint(tok[5], "P.td")
            require_cond(td > 0 && 0 <= tn <= td, "cover_tree: P tau out of range")
            w_c = invphi_arc_point(aj, cj, tn // td)
            poly = clipped_poly(x0, y0, x1, y1)
            require_cond(!isempty(poly), "cover_tree: empty poly on P leaf")
            for (px, py) in poly
                dx = iv_sub(iv_rat(px), w_c.re)
                dy = iv_sub(iv_rat(py), w_c.im)
                d2 = iv_add(iv_sq(dx), iv_sq(dy))
                require_cond(d2.hi < rho2_lo, "cover_tree: P leaf exceeds rho")
            end
            cntP += 1
        elseif tag == "G"
            require_cond(length(tok) >= 3, "cover_tree: bad G token")
            ks = as_int(tok[2], "G.k")
            require_cond(0 <= ks < 6, "cover_tree: bad G segment")
            ex_iv, ey_iv, s0_fr = segs_iv[ks + 1]
            poly = clipped_poly(x0, y0, x1, y1)
            require_cond(!isempty(poly) && length(poly) == length(tok) - 2, "cover_tree: G s-list mismatch")
            for idx_v in 1:length(poly)
                s_fr = parse_rat(tok[2 + idx_v], "G.s")
                require_cond(s0_fr <= s_fr <= R_fr, "cover_tree: G s outside [s0, R]")
                s_iv = iv_rat(s_fr)
                px, py = poly[idx_v]
                dx = iv_sub(iv_rat(px), iv_mul(s_iv, ex_iv))
                dy = iv_sub(iv_rat(py), iv_mul(s_iv, ey_iv))
                d2 = iv_add(iv_sq(dx), iv_sq(dy))
                require_cond(d2.hi < rho2_lo, "cover_tree: G leaf exceeds rho")
            end
            cntG += 1
        else
            throw(CertRejectError("cover_tree: unknown token '$tag'"))
        end
    end
    require_cond(pos == length(tokens) + 1, "cover_tree: trailing unused tokens")
    require_cond(cntP > 0 && cntG > 0 && cntC > 0, "cover_tree: vacuous cover")
    return splits, (O=cntO, C=cntC, P=cntP, G=cntG)
end

function verify_cert(cert)
    check_exact_keys(cert, Set(["schema","constant","direction","R","rho","target","cover_root_L","arcs","cover_tree"]), "root")
    require_cond(cert["schema"] == "c57c_ub_univalent_bloch_v1", "root: invalid schema")
    require_cond(cert["constant"] == "C_57c" && cert["direction"] == "UB", "root: constant/direction mismatch")

    R_fr = parse_rat(cert["R"], "R")
    rho_fr = parse_rat(cert["rho"], "rho")
    target_fr = parse_rat(cert["target"], "target")
    require_cond(R_fr > BigInt(2) && rho_fr > BigInt(1) && target_fr > BigInt(0), "root: bad R/rho/target")
    nw_wr = BigInt(65626800389) // (BigInt(10) ^ 11)
    require_cond(target_fr < nw_wr, "root: target does not beat [NW2026-57c]")

    arcs_raw = cert["arcs"]
    require_cond(arcs_raw isa Vector{Any} && !isempty(arcs_raw), "arcs: empty")
    arcs_X = Vector{Vector{Rational{BigInt}}}()
    arcs_y = Vector{Rational{BigInt}}()
    deg_ref = -1
    for (j, arc) in enumerate(arcs_raw)
        check_exact_keys(arc, Set(["X","y"]), "arcs[$j]")
        Xs = arc["X"]
        require_cond(Xs isa Vector{Any} && length(Xs) >= 2, "arcs[$j].X: invalid")
        if deg_ref < 0
            deg_ref = length(Xs) - 1
        else
            require_cond(length(Xs) - 1 == deg_ref, "arcs[$j]: degree mismatch")
        end
        push!(arcs_X, [parse_rat(s, "X") for s in Xs])
        push!(arcs_y, parse_rat(arc["y"], "y"))
    end

    verify_arcs_disjoint_exact(arcs_X, arcs_y)

    arcs_X_iv = [[iv_rat(c) for c in X] for X in arcs_X]
    y_ivs = [iv_rat(y) for y in arcs_y]
    splits, lc = verify_cover_tree(cert, R_fr, rho_fr, arcs_X_iv, y_ivs)

    b_ivs = [iv_rat(X[1]) for X in arcs_X]
    x_ivs = [iv_rat(X[end]) for X in arcs_X]
    J_iv = certify_J_lower(b_ivs, x_ivs, y_ivs)
    eps_iv = certify_eps_upper(arcs_X, arcs_y)

    # cap_ub = (1/4) * exp(-J_lo + 2*eps_hi)
    arg_iv = iv_add(iv_neg(J_iv), iv_mul(iv_int(2), eps_iv))
    cap_ub = iv_div(iv_exp(arg_iv), iv_int(4))

    R_iv = iv_rat(R_fr)
    R6_iv = iv_sq(iv_mul(R_iv, iv_sq(R_iv)))
    Dl_iv = iv_add(iv_mul(iv_rat(BigInt(9) // BigInt(8)), R6_iv), iv_int(9))
    rho_iv = iv_rat(rho_fr)
    rho3_iv = iv_mul(rho_iv, iv_sq(rho_iv))
    lhs_iv = iv_div(iv_mul(iv_mul(rho3_iv, Dl_iv), cap_ub), R6_iv)
    tgt_iv = iv_rat(target_fr)
    tgt3_iv = iv_mul(tgt_iv, iv_sq(tgt_iv))
    require_cond(lhs_iv.hi < tgt3_iv.lo, "Final Bloch inequality failed: (rho/rD)^3 >= target^3")
    return (n_arcs=length(arcs_X), deg=deg_ref, R=R_fr, rho=rho_fr, target=target_fr, splits=splits, lc=lc)
end

function nc1_c57c(c); c["bogus_extra"] = BigInt(1); end
function nc2_c57c(c); c["arcs"][2]["X"][1] = c["arcs"][1]["X"][1]; end
function nc3_c57c(c); c["arcs"][1]["y"] = "-1/100"; end
function nc4_c57c(c); pop!(c["cover_tree"]); end
function nc5_c57c(c); push!(c["cover_tree"], Any["O"]); end
function nc6_c57c(c)
    for i in 1:length(c["cover_tree"])
        if c["cover_tree"][i][1] == "P"
            c["cover_tree"][i] = Any["O"]; return
        end
    end
end
function nc7_c57c(c)
    for i in 1:length(c["cover_tree"])
        if c["cover_tree"][i][1] == "G"
            c["cover_tree"][i][3] = "10/1"; return
        end
    end
end
function nc8_c57c(c); c["target"] = "65626780/100000000"; end

function run_negative_controls(base_cert)
    controls = Tuple{String,Function}[
        ("NC1_unknown_root_key", nc1_c57c),
        ("NC2_duplicate_arc_base", nc2_c57c),
        ("NC3_negative_arc_y", nc3_c57c),
        ("NC4_truncated_quadtree", nc4_c57c),
        ("NC5_trailing_quadtree_token", nc5_c57c),
        ("NC6_forged_O_on_interior_box", nc6_c57c),
        ("NC7_forged_G_param_exceeds_R", nc7_c57c),
        ("NC8_target_overclaim", nc8_c57c),
    ]
    passed = 0
    for (name, mut) in controls
        forged = deepcopy(base_cert)
        mut(forged)
        rejected = false
        reason = ""
        try
            verify_cert(forged)
        catch err
            if err isa CertRejectError
                rejected = true; reason = err.msg
            else
                rethrow(err)
            end
        end
        require_cond(rejected, "NC FAILED TO REJECT: $name")
        passed += 1
        println("  [NC PASS $passed/$(length(controls))] $name -> REJECTED ($reason)")
    end
    return passed
end

function main()
    cert_path = isempty(ARGS) ? joinpath(@__DIR__, "c57c_ub_cert.json") : ARGS[1]
    raw = read(cert_path, String)
    cert = parse_strict_json(raw)
    res = verify_cert(cert)
    println("ENGINE 2 (JULIA PURE-STDLIB, 256-BIT OUTWARD MPFR, ZERO-FLOAT) PASS: C_57c UB (WR #59)")
    println("  Geometry       : $(res.n_arcs) arcs (deg $(res.deg)), exact de Casteljau disjoint")
    println("  Parameters     : R=$(res.R), rho=$(res.rho)")
    println("  Certified UB   : C_57c < $(res.target)")
    println("  Cover tree     : $(res.splits) splits, leaves=$(res.lc)")
    nc_ok = run_negative_controls(cert)
    println("  Negative ctrls : $nc_ok/$nc_ok forged certificates REJECTED")
end

main()
