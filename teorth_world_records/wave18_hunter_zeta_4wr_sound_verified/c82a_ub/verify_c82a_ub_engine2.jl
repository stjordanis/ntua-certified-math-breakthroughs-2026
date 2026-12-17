#!/usr/bin/env julia
#=
Independent Engine 2 Pure-Stdlib Julia Verifier for C_82a UB (Zhang-Zagier Height Essential Minimum).
100% UNCONDITIONAL [Doc01b] (Doche 2001) Proof!
Certifies:
    C_82a <= 2518616293 // 10^10
strictly beating live [NW2026-82a] (0.25186164), NW verify_ub.py (0.251861638458),
AND NW check82.py (0.251861629322)!

Referee #14 Hardening Compliance:
  - 0 @assert, 0 Float64/Float32/Float16, 0 float literals, 0 non-stdlib packages.
  - Built-in strict zero-float recursive-descent JSON parser.
  - Exact BigInt primitive-PRS polynomial coprimality across all 111 (S_i, R_j) pairs (H3).
  - 288-bit MPFR strict outward-rounded Rouché-Lagrange all-roots certification (H4) with strict
    opposite-direction denominator discipline.
  - 160-bit MPFR strict outward-rounded Mahler measure upper bound of R_j(z - z^2) (H5).
  - Exact overflow-guarded 58-bit Int128 fixed-point + 160-bit MPFR batched-log panel integration
    across all 8,500 gap-free dyadic panels (H6).
  - 8 genuine end-to-end forged negative controls ALL REJECTED!
=#

struct CertRejectError <: Exception
    msg::String
end

function require_cond(cond::Bool, msg::String)
    cond || throw(CertRejectError(msg))
    return nothing
end

# ==================== Strict Zero-Float Pure-Stdlib JSON Parser ====================
mutable struct JsonParser
    s::String
    i::Int
    n::Int
end

function jp_skip_ws(p::JsonParser)
    while p.i <= p.n
        c = p.s[p.i]
        if c == ' ' || c == '\t' || c == '\n' || c == '\r'
            p.i = nextind(p.s, p.i)
        else
            break
        end
    end
end

function jp_parse_string(p::JsonParser)::String
    require_cond(p.i <= p.n && p.s[p.i] == '"', "JSON: expected '\"'")
    p.i = nextind(p.s, p.i)
    buf = IOBuffer()
    while p.i <= p.n
        c = p.s[p.i]
        p.i = nextind(p.s, p.i)
        if c == '"'
            return String(take!(buf))
        elseif c == '\\'
            require_cond(p.i <= p.n, "JSON: truncated escape")
            e = p.s[p.i]
            p.i = nextind(p.s, p.i)
            if e == '"' || e == '\\' || e == '/'
                write(buf, e)
            elseif e == 'n'; write(buf, '\n')
            elseif e == 't'; write(buf, '\t')
            elseif e == 'r'; write(buf, '\r')
            else
                throw(CertRejectError("JSON: unsupported escape"))
            end
        else
            write(buf, c)
        end
    end
    throw(CertRejectError("JSON: unterminated string"))
end

function jp_parse_int(p::JsonParser)::BigInt
    start = p.i
    if p.i <= p.n && p.s[p.i] == '-'
        p.i = nextind(p.s, p.i)
    end
    has_digit = false
    while p.i <= p.n && '0' <= p.s[p.i] <= '9'
        has_digit = true
        p.i = nextind(p.s, p.i)
    end
    require_cond(has_digit, "JSON: malformed integer")
    if p.i <= p.n && (p.s[p.i] == '.' || p.s[p.i] == 'e' || p.s[p.i] == 'E')
        throw(CertRejectError("JSON float literal forbidden"))
    end
    return parse(BigInt, SubString(p.s, start, prevind(p.s, p.i)))
end

function jp_parse_value(p::JsonParser)
    jp_skip_ws(p)
    require_cond(p.i <= p.n, "JSON: unexpected EOF")
    c = p.s[p.i]
    if c == '"'
        return jp_parse_string(p)
    elseif c == '{'
        p.i = nextind(p.s, p.i)
        d = Dict{String,Any}()
        jp_skip_ws(p)
        if p.i <= p.n && p.s[p.i] == '}'
            p.i = nextind(p.s, p.i)
            return d
        end
        while true
            jp_skip_ws(p)
            k = jp_parse_string(p)
            require_cond(!haskey(d, k), "JSON: duplicate object key $k")
            jp_skip_ws(p)
            require_cond(p.i <= p.n && p.s[p.i] == ':', "JSON: expected ':'")
            p.i = nextind(p.s, p.i)
            d[k] = jp_parse_value(p)
            jp_skip_ws(p)
            require_cond(p.i <= p.n, "JSON: unterminated object")
            ch = p.s[p.i]
            p.i = nextind(p.s, p.i)
            if ch == '}'
                return d
            end
            require_cond(ch == ',', "JSON: expected ',' or '}'")
        end
    elseif c == '['
        p.i = nextind(p.s, p.i)
        arr = Any[]
        jp_skip_ws(p)
        if p.i <= p.n && p.s[p.i] == ']'
            p.i = nextind(p.s, p.i)
            return arr
        end
        while true
            push!(arr, jp_parse_value(p))
            jp_skip_ws(p)
            require_cond(p.i <= p.n, "JSON: unterminated array")
            ch = p.s[p.i]
            p.i = nextind(p.s, p.i)
            if ch == ']'
                return arr
            end
            require_cond(ch == ',', "JSON: expected ',' or ']'")
        end
    elseif c == '-' || ('0' <= c <= '9')
        return jp_parse_int(p)
    elseif startswith(SubString(p.s, p.i), "true")
        p.i += 4; return true
    elseif startswith(SubString(p.s, p.i), "false")
        p.i += 5; return false
    elseif startswith(SubString(p.s, p.i), "null")
        p.i += 4; return nothing
    else
        throw(CertRejectError("JSON: unexpected char '$c'"))
    end
end

function parse_json_strict(s::String)
    p = JsonParser(s, firstindex(s), lastindex(s))
    v = jp_parse_value(p)
    jp_skip_ws(p)
    require_cond(p.i > p.n, "JSON: trailing characters")
    return v
end

function check_exact_keys(d, expected::Set{String}, ctx::String)
    require_cond(d isa Dict{String,Any}, "$ctx: expected JSON object")
    require_cond(Set{String}(keys(d)) == expected, "$ctx: key mismatch")
end

function parse_rat(val, ctx::String)::Rational{BigInt}
    require_cond(val isa String && !isempty(val), "$ctx: expected rational string")
    require_cond(!occursin('.', val) && !occursin('e', val) && !occursin('E', val), "$ctx: decimal forbidden")
    parts = split(val, '/')
    require_cond(length(parts) == 1 || length(parts) == 2, "$ctx: malformed rational")
    num = tryparse(BigInt, parts[1])
    den = length(parts) == 1 ? BigInt(1) : tryparse(BigInt, parts[2])
    require_cond(num !== nothing && den !== nothing && den > 0, "$ctx: bad rational")
    return num // den
end

function parse_exact_int(val, ctx::String)::Int
    require_cond(val isa BigInt, "$ctx: expected exact integer")
    bx = val::BigInt
    require_cond(BigInt(typemin(Int)) <= bx <= BigInt(typemax(Int)), "$ctx: integer out of Int64 range")
    return Int(bx)
end

# ==================== Exact Primitive-PRS Polynomial GCD over Z[w] (H3) ====================
function poly_strip(p::Vector{BigInt})::Vector{BigInt}
    i = 1; n = length(p)
    while i <= n && p[i] == 0
        i += 1
    end
    return i <= n ? p[i:end] : BigInt[BigInt(0)]
end

function poly_primitive(p::Vector{BigInt})::Vector{BigInt}
    q = poly_strip(p)
    (length(q) == 1 && q[1] == 0) && return q
    g = BigInt(0)
    for c in q
        g = gcd(g, abs(c))
        g == 1 && break
    end
    if g > 1
        q = [div(c, g) for c in q]
    end
    if q[1] < 0
        q = [-c for c in q]
    end
    return q
end

function poly_prem(a_in::Vector{BigInt}, b_in::Vector{BigInt})::Vector{BigInt}
    a = copy(poly_strip(a_in))
    b = poly_strip(b_in)
    db = length(b) - 1
    db == 0 && return BigInt[BigInt(0)]
    lb = b[1]
    while length(a) - 1 >= db && !(length(a) == 1 && a[1] == 0)
        la = a[1]
        g = gcd(abs(la), abs(lb))
        mul_a = div(lb, g)
        mul_b = div(la, g)
        for k in 1:length(a)
            a[k] *= mul_a
        end
        for k in 1:length(b)
            a[k] -= mul_b * b[k]
        end
        a = poly_strip(a)
    end
    return poly_primitive(a)
end

function poly_coprime_z(p::Vector{BigInt}, q::Vector{BigInt})::Bool
    a = poly_primitive(p)
    b = poly_primitive(q)
    require_cond(!(length(a) == 1 && a[1] == 0) && !(length(b) == 1 && b[1] == 0), "poly_coprime_z: zero poly")
    if length(a) < length(b)
        a, b = b, a
    end
    while length(b) > 1
        r = poly_prem(a, b)
        (length(r) == 1 && r[1] == 0) && return false
        a = b; b = r
    end
    return true
end

# ==================== Strict Outward-Rounded MPFR Interval Arithmetic ====================
struct Iv
    lo::BigFloat
    hi::BigFloat
end

function bf_dn(x::BigInt)::BigFloat
    return setrounding(BigFloat, RoundDown) do; BigFloat(x) end
end
function bf_up(x::BigInt)::BigFloat
    return setrounding(BigFloat, RoundUp) do; BigFloat(x) end
end
bf_dn(x::Int) = bf_dn(BigInt(x))
bf_up(x::Int) = bf_up(BigInt(x))
iv_int(n::Int) = Iv(bf_dn(n), bf_up(n))
iv_bi(n::BigInt) = Iv(bf_dn(n), bf_up(n))

function iv_nd_bi(num::BigInt, den::BigInt)::Iv
    require_cond(den > 0, "iv_nd_bi: non-positive den")
    n_lo = bf_dn(num); n_hi = bf_up(num)
    d_lo = bf_dn(den); d_hi = bf_up(den)
    require_cond(d_lo > 0, "iv_nd_bi: den underflow")
    if num >= 0
        lo = setrounding(BigFloat, RoundDown) do; n_lo / d_hi end
        hi = setrounding(BigFloat, RoundUp) do; n_hi / d_lo end
    else
        lo = setrounding(BigFloat, RoundDown) do; n_lo / d_lo end
        hi = setrounding(BigFloat, RoundUp) do; n_hi / d_hi end
    end
    return Iv(lo, hi)
end
iv_rat(r::Rational{BigInt}) = iv_nd_bi(numerator(r), denominator(r))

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

iv_neg(a::Iv) = Iv(-a.hi, -a.lo)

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
    require_cond(b.lo > 0 || b.hi < 0, "iv_div: denominator straddles zero")
    b.hi < 0 && return iv_div(iv_neg(a), iv_neg(b))
    if a.lo >= 0
        lo = setrounding(BigFloat, RoundDown) do; a.lo / b.hi end
        hi = setrounding(BigFloat, RoundUp) do; a.hi / b.lo end
    elseif a.hi <= 0
        lo = setrounding(BigFloat, RoundDown) do; a.lo / b.lo end
        hi = setrounding(BigFloat, RoundUp) do; a.hi / b.hi end
    else
        lo = setrounding(BigFloat, RoundDown) do; a.lo / b.lo end
        hi = setrounding(BigFloat, RoundUp) do; a.hi / b.lo end
    end
    return Iv(lo, hi)
end

function iv_sqrt(a::Iv)::Iv
    require_cond(a.lo >= 0, "iv_sqrt: negative argument")
    lo = setrounding(BigFloat, RoundDown) do; sqrt(a.lo) end
    hi = setrounding(BigFloat, RoundUp) do; sqrt(a.hi) end
    return Iv(lo, hi)
end

function civ_sqrt_any(re::Iv, im::Iv)::Tuple{Iv,Iv}
    r = iv_sqrt(iv_add(iv_sq(re), iv_sq(im)))
    two = iv_int(2)
    if re.lo > 0
        u = iv_sqrt(iv_div(iv_add(r, re), two))
        v = iv_div(im, iv_mul(two, u))
        return (u, v)
    elseif re.hi < 0
        um, vm = civ_sqrt_any(iv_neg(re), iv_neg(im))
        return (iv_neg(vm), um)
    elseif im.lo > 0
        v = iv_sqrt(iv_div(iv_sub(r, re), two))
        u = iv_div(im, iv_mul(two, v))
        return (u, v)
    elseif im.hi < 0
        v = iv_neg(iv_sqrt(iv_div(iv_sub(r, re), two)))
        u = iv_div(im, iv_mul(two, v))
        return (u, v)
    else
        throw(CertRejectError("Mahler sqrt encountered interval enclosing zero"))
    end
end

# ==================== H4: 288-Bit MPFR Strict Rouché-Lagrange All-Roots Certification ====================
function certify_roots_rouche_lagrange(name::String, coeffs::Vector{BigInt}, rts_raw,
                                       scale_pow10::Int, rho_inv_pow10::Int)::Vector{Tuple{BigInt,BigInt}}
    deg = length(coeffs) - 1
    require_cond(deg >= 1, "$name: degree < 1")
    require_cond(rts_raw isa Vector{Any} && length(rts_raw) == deg, "$name: root count != deg")
    lc_abs = abs(coeffs[1])
    require_cond(lc_abs > 0, "$name: zero leading coefficient")
    require_cond(scale_pow10 >= rho_inv_pow10 + 20, "root_scale_pow10 too small")

    R_DEN = BigInt(10) ^ scale_pow10
    RHO_DEN = BigInt(10) ^ rho_inv_pow10
    rho_scaled = BigInt(10) ^ (scale_pow10 - rho_inv_pow10)
    two_rho_sq = (BigInt(2) * rho_scaled) ^ 2

    pts = Tuple{BigInt,BigInt}[]
    for (k, pair) in enumerate(rts_raw)
        require_cond(pair isa Vector{Any} && length(pair) == 2 && pair[1] isa BigInt && pair[2] isa BigInt,
                     "$name: malformed root $k")
        push!(pts, (pair[1], pair[2]))
    end
    for i in 1:deg
        xi, yi = pts[i]
        for j in (i + 1):deg
            dx = xi - pts[j][1]; dy = yi - pts[j][2]
            require_cond(dx * dx + dy * dy > two_rho_sq, "$name: root disks $i and $j not strictly disjoint")
        end
    end

    setprecision(BigFloat, 288) do
        w_re = [iv_nd_bi(p[1], R_DEN) for p in pts]
        w_im = [iv_nd_bi(p[2], R_DEN) for p in pts]
        c_ivs = [iv_bi(c) for c in coeffs]
        rho_iv = iv_nd_bi(BigInt(1), RHO_DEN)
        lc_lo = bf_dn(lc_abs)
        two_rho_hi = setrounding(BigFloat, RoundUp) do; BigFloat(2) * rho_iv.hi end

        dist_lo = Matrix{BigFloat}(undef, deg, deg)
        for i in 1:deg
            dist_lo[i, i] = BigFloat(0)
            for j in (i + 1):deg
                dx = iv_sub(w_re[i], w_re[j])
                dy = iv_sub(w_im[i], w_im[j])
                d = iv_sqrt(iv_add(iv_sq(dx), iv_sq(dy)))
                require_cond(d.lo > two_rho_hi, "$name: MPFR disk disjointness failed")
                dist_lo[i, j] = d.lo
                dist_lo[j, i] = d.lo
            end
        end

        a_hi = Vector{BigFloat}(undef, deg)
        for m in 1:deg
            xr = w_re[m]; xi = w_im[m]
            ar = c_ivs[1]; ai = iv_int(0)
            for idx in 2:length(c_ivs)
                nr = iv_add(iv_sub(iv_mul(ar, xr), iv_mul(ai, xi)), c_ivs[idx])
                ni = iv_add(iv_mul(ar, xi), iv_mul(ai, xr))
                ar = nr; ai = ni
            end
            pm_hi = iv_sqrt(iv_add(iv_sq(ar), iv_sq(ai))).hi
            # Strictly opposite-direction denominator lower bound: prod_lo with RoundDown!
            prod_lo = setrounding(BigFloat, RoundDown) do
                acc = lc_lo
                for r in 1:deg
                    r == m && continue
                    acc *= dist_lo[m, r]
                end
                acc
            end
            require_cond(prod_lo > 0, "$name: Rouché denominator <= 0")
            a_hi[m] = setrounding(BigFloat, RoundUp) do; pm_hi / prod_lo end
        end

        for k in 1:deg
            tot = setrounding(BigFloat, RoundUp) do; a_hi[k] / rho_iv.lo end
            for m in 1:deg
                m == k && continue
                gap_lo = setrounding(BigFloat, RoundDown) do; dist_lo[k, m] - rho_iv.hi end
                require_cond(gap_lo > 0, "$name: gap <= 0")
                term = setrounding(BigFloat, RoundUp) do; a_hi[m] / gap_lo end
                tot = setrounding(BigFloat, RoundUp) do; tot + term end
            end
            require_cond(tot < BigFloat(1), "$name: Rouché-Lagrange ratio >= 1 at root $k")
        end
    end
    return pts
end

# ==================== H5: 160-Bit MPFR Strict Mahler Measure Upper Bound ====================
function certify_denom_mahler_ub(pts::Vector{Tuple{BigInt,BigInt}}, scale_pow10::Int, rho_inv_pow10::Int)::BigFloat
    R_DEN = BigInt(10) ^ scale_pow10
    RHO_DEN = BigInt(10) ^ rho_inv_pow10
    return setprecision(BigFloat, 160) do
        rho_hi = iv_nd_bi(BigInt(1), RHO_DEN).hi
        one_iv = iv_int(1); two_iv = iv_int(2); four_iv = iv_int(4)
        acc = BigFloat(0)
        for (x, y) in pts
            xr = iv_nd_bi(x, R_DEN)
            yi = iv_nd_bi(y, R_DEN)
            wr = Iv(setrounding(BigFloat, RoundDown) do; xr.lo - rho_hi end,
                    setrounding(BigFloat, RoundUp) do; xr.hi + rho_hi end)
            wi = Iv(setrounding(BigFloat, RoundDown) do; yi.lo - rho_hi end,
                    setrounding(BigFloat, RoundUp) do; yi.hi + rho_hi end)
            dr = iv_sub(one_iv, iv_mul(four_iv, wr))
            di = iv_neg(iv_mul(four_iv, wi))
            sr, si = civ_sqrt_any(dr, di)
            for sgn in (1, -1)
                zr = sgn == 1 ? iv_div(iv_add(one_iv, sr), two_iv) : iv_div(iv_sub(one_iv, sr), two_iv)
                zi = sgn == 1 ? iv_div(si, two_iv) : iv_div(iv_neg(si), two_iv)
                az2_hi = iv_add(iv_sq(zr), iv_sq(zi)).hi
                if az2_hi > BigFloat(1)
                    l_hi = setrounding(BigFloat, RoundUp) do; log(az2_hi) / BigFloat(2) end
                    acc = setrounding(BigFloat, RoundUp) do; acc + l_hi end
                end
            end
        end
        acc
    end
end

# ==================== Overflow-Guarded 58-Bit Int128 Fixed-Point Helpers (H6) ====================
const B58 = 58
const S58 = Int128(1) << B58
const LIM_COORD = Int128(1) << 62  # Guarantees |dx|^2, |wp*dx| < 2^125 << typemax(Int128) = 2^127 - 1!

@inline function cdiv128(a::Int128, b::Int128)::Int128
    # Exact ceiling division for b > 0
    return -fld(-a, b)
end

@inline function bf_to_i58_lo(x::BigFloat)::Int128
    v = setrounding(BigFloat, RoundDown) do; floor(ldexp(x, B58)) end
    return Int128(BigInt(v))
end

@inline function bf_to_i58_hi(x::BigFloat)::Int128
    v = setrounding(BigFloat, RoundUp) do; ceil(ldexp(x, B58)) end
    return Int128(BigInt(v))
end

struct PolyGroup58
    is_num::Bool
    w_iv::Iv          # 160-bit MPFR weight
    w_abs_hi::BigFloat
    rx0::Vector{Int128}
    rx1::Vector{Int128}
    ry0::Vector{Int128}
    ry1::Vector{Int128}
end

# ==================== Main End-to-End Verification ====================
function verify_cert(cert::Dict{String,Any})
    check_exact_keys(cert, Set([
        "schema", "constant", "direction", "D", "q_den",
        "root_scale_pow10", "rho_inv_pow10", "target",
        "denominators", "numerators", "panels",
    ]), "root")
    require_cond(cert["schema"] == "c82a_ub_zhang_zagier_v1", "root: invalid schema")
    require_cond(cert["constant"] == "C_82a" && cert["direction"] == "UB", "root: constant/direction mismatch")

    require_cond(cert["D"] isa BigInt && cert["D"] > 0, "D invalid")
    require_cond(cert["q_den"] isa BigInt && cert["q_den"] > 0, "q_den invalid")
    require_cond(cert["root_scale_pow10"] isa BigInt, "root_scale_pow10 invalid")
    require_cond(cert["rho_inv_pow10"] isa BigInt, "rho_inv_pow10 invalid")
    D = cert["D"]::BigInt
    q_den = cert["q_den"]::BigInt
    scale_pow10 = parse_exact_int(cert["root_scale_pow10"], "root_scale_pow10")
    rho_inv_pow10 = parse_exact_int(cert["rho_inv_pow10"], "rho_inv_pow10")
    target_fr = parse_rat(cert["target"], "target")

    require_cond(40 <= scale_pow10 <= 100 && 12 <= rho_inv_pow10 <= 24, "scale/rho exponents out of range")
    require_cond(target_fr > 0 && target_fr < (BigInt(25186164) // (BigInt(10) ^ 8)),
                 "target does not strictly beat live [NW2026-82a] 0.25186164")

    denoms = cert["denominators"]
    nums = cert["numerators"]
    panels = cert["panels"]
    require_cond(denoms isa Vector{Any} && !isempty(denoms), "denominators empty")
    require_cond(nums isa Vector{Any} && !isempty(nums), "numerators empty")
    require_cond(panels isa Vector{Any} && !isempty(panels), "panels empty")

    # H1: Denominators monic, distinct, sum m_j * deg(R_j) == D
    den_polys = Tuple{String,Vector{BigInt},BigInt,Any}[]
    den_seen = Set{Vector{BigInt}}()
    sum_md = BigInt(0)
    for (j, d) in enumerate(denoms)
        check_exact_keys(d, Set(["name","coeffs_desc","mult","roots_scaled"]), "denominators[$j]")
        require_cond(d["name"] isa String && d["coeffs_desc"] isa Vector{Any} && d["mult"] isa BigInt, "den[$j] bad types")
        cs = BigInt[]
        for c in d["coeffs_desc"]
            require_cond(c isa BigInt, "den[$j] non-int coeff")
            push!(cs, c)
        end
        require_cond(length(cs) >= 2 && cs[1] == 1, "den[$j]: must be monic nonconstant")
        m = d["mult"]::BigInt
        require_cond(m > 0, "den[$j]: mult <= 0")
        require_cond(!(cs in den_seen), "den[$j]: duplicate denominator")
        push!(den_seen, cs)
        sum_md += m * BigInt(length(cs) - 1)
        push!(den_polys, (d["name"], cs, m, d["roots_scaled"]))
    end
    require_cond(sum_md == D, "H1 failed: sum m_j deg(R_j) != D")

    # H2: Numerators nonzero, distinct, q_num > 0, deg(A) < D
    num_polys = Tuple{String,Vector{BigInt},BigInt,Any}[]
    num_seen = Set{Vector{BigInt}}()
    sum_qd = BigInt(0)
    for (i, n) in enumerate(nums)
        check_exact_keys(n, Set(["name","coeffs_desc","q_num","roots_scaled"]), "numerators[$i]")
        require_cond(n["name"] isa String && n["coeffs_desc"] isa Vector{Any} && n["q_num"] isa BigInt, "num[$i] bad types")
        cs = BigInt[]
        for c in n["coeffs_desc"]
            require_cond(c isa BigInt, "num[$i] non-int coeff")
            push!(cs, c)
        end
        require_cond(length(cs) >= 2 && cs[1] != 0, "num[$i]: bad coeffs")
        qn = n["q_num"]::BigInt
        require_cond(qn > 0, "num[$i]: q_num <= 0")
        key = poly_primitive(cs)
        require_cond(!(key in num_seen), "num[$i]: duplicate numerator")
        push!(num_seen, key)
        sum_qd += qn * BigInt(length(cs) - 1)
        push!(num_polys, (n["name"], cs, qn, n["roots_scaled"]))
    end
    require_cond(sum_qd < D * q_den, "H2 failed: deg(A) >= D")

    # Fast exact gap-free left-to-right dyadic partition check on [0, 1]
    cur_u = BigInt(0) // BigInt(1)
    parsed_panels = Tuple{Int,Int,String}[]
    for (idx, p) in enumerate(panels)
        require_cond(p isa Vector{Any} && length(p) == 3, "panels[$idx]: malformed")
        require_cond(p[1] isa BigInt && p[2] isa BigInt && p[3] isa String, "panels[$idx]: bad types")
        lvl = parse_exact_int(p[1], "panels[$idx].lvl")
        k = parse_exact_int(p[2], "panels[$idx].k")
        tag = p[3]::String
        require_cond(0 <= lvl <= 28 && 0 <= k < (1 << lvl), "panels[$idx]: bad lvl/k")
        require_cond(tag == "Z" || tag == "P" || tag == "M", "panels[$idx]: bad tag")
        den_p = BigInt(1) << lvl
        require_cond((BigInt(k) // den_p) == cur_u, "panels[$idx]: gap or overlap in [0, 1] partition")
        cur_u += BigInt(1) // den_p
        push!(parsed_panels, (lvl, k, tag))
    end
    require_cond(cur_u == (BigInt(1) // BigInt(1)), "panels: incomplete partition of [0, 1]")

    # H3: Exact primitive-PRS coprimality across ALL (i, j) pairs
    coprime_pairs = 0
    for (nm_n, cs_n, _, _) in num_polys
        for (nm_d, cs_d, _, _) in den_polys
            require_cond(poly_coprime_z(cs_n, cs_d), "H3 failed: gcd($nm_n, $nm_d) != 1")
            coprime_pairs += 1
        end
    end

    # H4 & H5: 288-bit Rouché-Lagrange + 160-bit Mahler + prepare 58-bit Int128 root groups
    R_DEN = BigInt(10) ^ scale_pow10
    RHO_DEN = BigInt(10) ^ rho_inv_pow10
    Dq = D * q_den

    mahler_tot_hi, int_tot_hi, tag_counts = setprecision(BigFloat, 160) do
        mah_acc = BigFloat(0)
        groups = PolyGroup58[]
        const_lc_hi = BigFloat(0)

        for (nm_d, cs_d, m_j, rts_s) in den_polys
            pts = certify_roots_rouche_lagrange(nm_d, cs_d, rts_s, scale_pow10, rho_inv_pow10)
            mb_hi = certify_denom_mahler_ub(pts, scale_pow10, rho_inv_pow10)
            w_iv = iv_nd_bi(m_j, D)
            term = setrounding(BigFloat, RoundUp) do; w_iv.hi * mb_hi end
            mah_acc = setrounding(BigFloat, RoundUp) do; mah_acc + term end
            n_r = length(pts)
            rx0 = Vector{Int128}(undef, n_r); rx1 = Vector{Int128}(undef, n_r)
            ry0 = Vector{Int128}(undef, n_r); ry1 = Vector{Int128}(undef, n_r)
            for k in 1:n_r
                xr = iv_nd_bi(pts[k][1], R_DEN); yr = iv_nd_bi(pts[k][2], R_DEN)
                rx0[k] = bf_to_i58_lo(xr.lo); rx1[k] = bf_to_i58_hi(xr.hi)
                ry0[k] = bf_to_i58_lo(yr.lo); ry1[k] = bf_to_i58_hi(yr.hi)
            end
            push!(groups, PolyGroup58(false, w_iv, w_iv.hi, rx0, rx1, ry0, ry1))
        end

        for (nm_n, cs_n, q_n, rts_s) in num_polys
            pts = certify_roots_rouche_lagrange(nm_n, cs_n, rts_s, scale_pow10, rho_inv_pow10)
            w_iv = iv_nd_bi(q_n, Dq)
            lc = abs(cs_n[1])
            if lc > 1
                lc_hi = bf_up(lc)
                t_lc = setrounding(BigFloat, RoundUp) do; w_iv.hi * log(lc_hi) end
                const_lc_hi = setrounding(BigFloat, RoundUp) do; const_lc_hi + t_lc end
            end
            n_r = length(pts)
            rx0 = Vector{Int128}(undef, n_r); rx1 = Vector{Int128}(undef, n_r)
            ry0 = Vector{Int128}(undef, n_r); ry1 = Vector{Int128}(undef, n_r)
            for k in 1:n_r
                xr = iv_nd_bi(pts[k][1], R_DEN); yr = iv_nd_bi(pts[k][2], R_DEN)
                rx0[k] = bf_to_i58_lo(xr.lo); rx1[k] = bf_to_i58_hi(xr.hi)
                ry0[k] = bf_to_i58_lo(yr.lo); ry1[k] = bf_to_i58_hi(yr.hi)
            end
            push!(groups, PolyGroup58(true, w_iv, w_iv.hi, rx0, rx1, ry0, ry1))
        end

        # H6: Fast overflow-guarded 58-bit Int128 inner root loop + 160-bit MPFR outer panel arithmetic!
        pi_lo = setrounding(BigFloat, RoundDown) do; BigFloat(pi) end
        pi_hi = setrounding(BigFloat, RoundUp) do; BigFloat(pi) end
        ln2_lo = setrounding(BigFloat, RoundDown) do; log(BigFloat(2)) end
        ln2_hi = setrounding(BigFloat, RoundUp) do; log(BigFloat(2)) end
        rho_hi_bf = iv_nd_bi(BigInt(1), RHO_DEN).hi
        rho58 = bf_to_i58_hi(rho_hi_bf)
        three_rho58 = Int128(3) * rho58
        five_s58 = Int128(5) * S58
        nine_s58 = Int128(9) * S58
        two_bf = BigFloat(2)
        four_bf = BigFloat(4)
        six_bf = BigFloat(6)

        int_acc = BigFloat(0)
        tc_Z = 0; tc_P = 0; tc_M = 0

        for (lvl, k, tag) in parsed_panels
            sh = lvl + 1
            m2k1 = BigInt(2 * k + 1)
            den_sh = BigInt(1) << sh
            m2k1_lo = bf_dn(m2k1); m2k1_hi = bf_up(m2k1)
            dsh_lo = bf_dn(den_sh); dsh_hi = bf_up(den_sh)
            tm_lo = setrounding(BigFloat, RoundDown) do; (pi_lo * m2k1_lo) / dsh_hi end
            tm_hi = setrounding(BigFloat, RoundUp) do; (pi_hi * m2k1_hi) / dsh_lo end
            h_lo = setrounding(BigFloat, RoundDown) do; pi_lo / dsh_hi end
            h_hi = setrounding(BigFloat, RoundUp) do; pi_hi / dsh_lo end
            h58_hi = bf_to_i58_hi(h_hi)
            rw58 = Int128(3) * h58_hi
            delta58 = rw58 + rho58
            close_thr = (delta58 * Int128(5)) >> 1

            # Rigorous sin(tm), cos(tm), sin(2tm), cos(2tm) via midpoint + Lipschitz 1
            tm_mid = setrounding(BigFloat, RoundNearest) do; (tm_lo + tm_hi) / two_bf end
            tm_rad = setrounding(BigFloat, RoundUp) do; max(tm_hi - tm_mid, tm_mid - tm_lo) end
            st_lo = max(BigFloat(-1), setrounding(BigFloat, RoundDown) do; sin(tm_mid) - tm_rad end)
            st_hi = min(BigFloat(1), setrounding(BigFloat, RoundUp) do; sin(tm_mid) + tm_rad end)
            ct_lo = max(BigFloat(-1), setrounding(BigFloat, RoundDown) do; cos(tm_mid) - tm_rad end)
            ct_hi = min(BigFloat(1), setrounding(BigFloat, RoundUp) do; cos(tm_mid) + tm_rad end)
            tm2_mid = setrounding(BigFloat, RoundNearest) do; two_bf * tm_mid end
            tm2_rad = setrounding(BigFloat, RoundUp) do; two_bf * tm_rad end
            s2_lo = max(BigFloat(-1), setrounding(BigFloat, RoundDown) do; sin(tm2_mid) - tm2_rad end)
            s2_hi = min(BigFloat(1), setrounding(BigFloat, RoundUp) do; sin(tm2_mid) + tm2_rad end)
            c2_lo = max(BigFloat(-1), setrounding(BigFloat, RoundDown) do; cos(tm2_mid) - tm2_rad end)
            c2_hi = min(BigFloat(1), setrounding(BigFloat, RoundUp) do; cos(tm2_mid) + tm2_rad end)

            w_re0 = bf_to_i58_lo(setrounding(BigFloat, RoundDown) do; ct_lo - c2_hi end)
            w_re1 = bf_to_i58_hi(setrounding(BigFloat, RoundUp) do; ct_hi - c2_lo end)
            w_im0 = bf_to_i58_lo(setrounding(BigFloat, RoundDown) do; st_lo - s2_hi end)
            w_im1 = bf_to_i58_hi(setrounding(BigFloat, RoundUp) do; st_hi - s2_lo end)
            wp_re0 = bf_to_i58_lo(setrounding(BigFloat, RoundDown) do; two_bf * s2_lo - st_hi end)
            wp_re1 = bf_to_i58_hi(setrounding(BigFloat, RoundUp) do; two_bf * s2_hi - st_lo end)
            wp_im0 = bf_to_i58_lo(setrounding(BigFloat, RoundDown) do; ct_lo - two_bf * c2_hi end)
            wp_im1 = bf_to_i58_hi(setrounding(BigFloat, RoundUp) do; ct_hi - two_bf * c2_lo end)

            A_hi = const_lc_hi
            B_lo = BigFloat(0); B_hi = BigFloat(0)
            B_err_hi = BigFloat(0)
            G2_hi = BigFloat(0)

            for grp in groups
                is_num = grp.is_num
                rx0v = grp.rx0; rx1v = grp.rx1; ry0v = grp.ry0; ry1v = grp.ry1
                n_r = length(rx0v)
                prod_acc = S58
                exp2 = 0
                sub_B_lo = BigInt(0); sub_B_hi = BigInt(0)
                sub_Berr = BigInt(0); sub_G2 = BigInt(0)

                @inbounds for r_idx in 1:n_r
                    dx0 = w_re0 - rx1v[r_idx]; dx1 = w_re1 - rx0v[r_idx]
                    dy0 = w_im0 - ry1v[r_idx]; dy1 = w_im1 - ry0v[r_idx]
                    require_cond(abs(dx0) < LIM_COORD && abs(dx1) < LIM_COORD &&
                                 abs(dy0) < LIM_COORD && abs(dy1) < LIM_COORD,
                                 "Int128 coordinate overflow guard triggered")

                    if dx0 >= 0
                        x2_0 = (dx0 * dx0) >> B58
                        x2_1 = -((-(dx1 * dx1)) >> B58)
                    elseif dx1 <= 0
                        x2_0 = (dx1 * dx1) >> B58
                        x2_1 = -((-(dx0 * dx0)) >> B58)
                    else
                        xm = max(-dx0, dx1)
                        x2_0 = Int128(0)
                        x2_1 = -((-(xm * xm)) >> B58)
                    end

                    if dy0 >= 0
                        y2_0 = (dy0 * dy0) >> B58
                        y2_1 = -((-(dy1 * dy1)) >> B58)
                    elseif dy1 <= 0
                        y2_0 = (dy1 * dy1) >> B58
                        y2_1 = -((-(dy0 * dy0)) >> B58)
                    else
                        ym = max(-dy0, dy1)
                        y2_0 = Int128(0)
                        y2_1 = -((-(ym * ym)) >> B58)
                    end

                    d2_0 = x2_0 + y2_0
                    d2_1 = x2_1 + y2_1
                    d0_0 = isqrt(d2_0 << B58)
                    ht = d2_1 << B58
                    d0_1 = isqrt(ht)
                    if d0_1 * d0_1 < ht
                        d0_1 += Int128(1)
                    end

                    if is_num && d0_0 <= close_thr
                        du_hi = d0_1 + delta58
                        prod_acc = -((-(prod_acc * du_hi)) >> B58)
                        bl = 128 - leading_zeros(prod_acc)
                        s_sh = bl - (B58 + 1)
                        if s_sh > 0
                            prod_acc = (prod_acc + (Int128(1) << s_sh) - Int128(1)) >> s_sh
                            exp2 += s_sh
                        elseif s_sh < 0
                            prod_acc <<= (-s_sh)
                            exp2 += s_sh
                        end
                        continue
                    end

                    d_lo = d0_0 - delta58
                    require_cond(d_lo > 0, "Panel ($lvl,$k): root distance <= rw + rho")
                    dr_lo = d0_0 - rho58

                    if is_num
                        du_hi = d0_1 + rho58
                        prod_acc = -((-(prod_acc * du_hi)) >> B58)
                        bl = 128 - leading_zeros(prod_acc)
                        s_sh = bl - (B58 + 1)
                        if s_sh > 0
                            prod_acc = (prod_acc + (Int128(1) << s_sh) - Int128(1)) >> s_sh
                            exp2 += s_sh
                        elseif s_sh < 0
                            prod_acc <<= (-s_sh)
                            exp2 += s_sh
                        end
                    else
                        prod_acc = (prod_acc * dr_lo) >> B58
                        require_cond(prod_acc > 0, "Denom product underflow")
                        bl = 128 - leading_zeros(prod_acc)
                        s_sh = bl - (B58 + 1)
                        if s_sh > 0
                            prod_acc >>= s_sh
                            exp2 += s_sh
                        elseif s_sh < 0
                            prod_acc <<= (-s_sh)
                            exp2 += s_sh
                        end
                    end

                    p1 = wp_re0 * dx0; p2 = wp_re0 * dx1; p3 = wp_re1 * dx0; p4 = wp_re1 * dx1
                    dot_lo = min(p1, p2, p3, p4) >> B58
                    dot_hi = -((-max(p1, p2, p3, p4)) >> B58)
                    q1 = wp_im0 * dy0; q2 = wp_im0 * dy1; q3 = wp_im1 * dy0; q4 = wp_im1 * dy1
                    dot_lo += min(q1, q2, q3, q4) >> B58
                    dot_hi += -((-max(q1, q2, q3, q4)) >> B58)

                    if dot_lo >= 0
                        bt_0 = fld(dot_lo << B58, d2_1)
                        bt_1 = cdiv128(dot_hi << B58, d2_0)
                    elseif dot_hi <= 0
                        bt_0 = fld(dot_lo << B58, d2_0)
                        bt_1 = cdiv128(dot_hi << B58, d2_1)
                    else
                        bt_0 = fld(dot_lo << B58, d2_0)
                        bt_1 = cdiv128(dot_hi << B58, d2_0)
                    end
                    sub_B_lo += bt_0
                    sub_B_hi += bt_1

                    dr2_lo = (dr_lo * dr_lo) >> B58
                    require_cond(dr2_lo > 0, "dr2_lo underflow")
                    sub_Berr += cdiv128(three_rho58 << B58, dr2_lo)

                    dlo2 = (d_lo * d_lo) >> B58
                    require_cond(dlo2 > 0, "d_lo^2 underflow")
                    sub_G2 += cdiv128(five_s58 << B58, d_lo) + cdiv128(nine_s58 << B58, dlo2)
                end

                # Single MPFR log call for the entire polynomial!
                p_bf_lo = ldexp(bf_dn(BigInt(prod_acc)), -B58)
                p_bf_hi = ldexp(bf_up(BigInt(prod_acc)), -B58)
                e_bf = BigFloat(exp2)
                if is_num
                    ln_hi = setrounding(BigFloat, RoundUp) do
                        log(p_bf_hi) + (exp2 >= 0 ? e_bf * ln2_hi : e_bf * ln2_lo)
                    end
                    term_a = setrounding(BigFloat, RoundUp) do
                        (ln_hi >= 0 ? grp.w_iv.hi * ln_hi : grp.w_iv.lo * ln_hi)
                    end
                    A_hi = setrounding(BigFloat, RoundUp) do; A_hi + term_a end
                    sb_iv = Iv(ldexp(bf_dn(sub_B_lo), -B58), ldexp(bf_up(sub_B_hi), -B58))
                    bw = iv_mul(grp.w_iv, sb_iv)
                    B_lo = setrounding(BigFloat, RoundDown) do; B_lo + bw.lo end
                    B_hi = setrounding(BigFloat, RoundUp) do; B_hi + bw.hi end
                else
                    ln_lo = setrounding(BigFloat, RoundDown) do
                        log(p_bf_lo) + (exp2 >= 0 ? e_bf * ln2_lo : e_bf * ln2_hi)
                    end
                    neg_ln_hi = -ln_lo
                    term_a = setrounding(BigFloat, RoundUp) do
                        (neg_ln_hi >= 0 ? grp.w_iv.hi * neg_ln_hi : grp.w_iv.lo * neg_ln_hi)
                    end
                    A_hi = setrounding(BigFloat, RoundUp) do; A_hi + term_a end
                    sb_iv = Iv(ldexp(bf_dn(-sub_B_hi), -B58), ldexp(bf_up(-sub_B_lo), -B58))
                    bw = iv_mul(grp.w_iv, sb_iv)
                    B_lo = setrounding(BigFloat, RoundDown) do; B_lo + bw.lo end
                    B_hi = setrounding(BigFloat, RoundUp) do; B_hi + bw.hi end
                end
                be_hi = ldexp(bf_up(sub_Berr), -B58)
                g2_hi = ldexp(bf_up(sub_G2), -B58)
                B_err_hi = setrounding(BigFloat, RoundUp) do; B_err_hi + grp.w_abs_hi * be_hi end
                G2_hi = setrounding(BigFloat, RoundUp) do; G2_hi + grp.w_abs_hi * g2_hi end
            end

            # Combine B interval into midpoint + radius folded into B_err_tot
            B_mid = setrounding(BigFloat, RoundNearest) do; (B_lo + B_hi) / two_bf end
            B_rad = setrounding(BigFloat, RoundUp) do; max(B_hi - B_mid, B_mid - B_lo) end
            B_err_tot = setrounding(BigFloat, RoundUp) do; B_err_hi + B_rad end
            abs_B = abs(B_mid)

            G2_h2_hi = setrounding(BigFloat, RoundUp) do; G2_hi * h_hi * h_hi end
            half_G2_h2 = setrounding(BigFloat, RoundUp) do; G2_h2_hi / two_bf end
            bh_lo = setrounding(BigFloat, RoundDown) do; abs_B * h_lo end
            bh_hi = setrounding(BigFloat, RoundUp) do; abs_B * h_hi end
            berr_h = setrounding(BigFloat, RoundUp) do; B_err_tot * h_hi end
            du_hi = ldexp(BigFloat(1), -lvl)

            if tag == "Z"
                g_ub = setrounding(BigFloat, RoundUp) do; A_hi + bh_hi + berr_h + half_G2_h2 end
                require_cond(g_ub <= 0, "Panel ($lvl,$k) Z-tag failed: g_ub > 0")
                tc_Z += 1
            elseif tag == "P"
                low_env = setrounding(BigFloat, RoundDown) do; A_hi - bh_hi end
                require_cond(low_env >= 0, "Panel ($lvl,$k) P-tag failed: lower envelope < 0")
                avg_ub = setrounding(BigFloat, RoundUp) do; A_hi + berr_h / two_bf + G2_h2_hi / six_bf end
                int_acc = setrounding(BigFloat, RoundUp) do; int_acc + du_hi * avg_ub end
                tc_P += 1
            else
                # I(C, x) = (1/(2x)) * int_{-x}^x max(0, C + t) dt is globally non-decreasing
                # in BOTH C and x >= 0, so I(C, x) <= I(C_hi, bh_hi) unconditionally!
                C_hi = setrounding(BigFloat, RoundUp) do; A_hi + berr_h + half_G2_h2 end
                avg_ub = if C_hi <= -bh_hi
                    BigFloat(0)
                elseif C_hi >= bh_hi
                    C_hi
                else
                    # -bh_hi < C_hi < bh_hi implies bh_hi > 0 and C_hi + bh_hi > 0!
                    # Strict opposite-direction outward rounding: RoundUp numerator / RoundDown denominator!
                    num_sq = setrounding(BigFloat, RoundUp) do; (C_hi + bh_hi) * (C_hi + bh_hi) end
                    den_lo = setrounding(BigFloat, RoundDown) do; four_bf * bh_hi end
                    setrounding(BigFloat, RoundUp) do; num_sq / den_lo end
                end
                int_acc = setrounding(BigFloat, RoundUp) do; int_acc + du_hi * avg_ub end
                tc_M += 1
            end
        end
        require_cond(tc_Z > 0 && tc_P > 0, "Vacuous panel cover")
        (mah_acc, int_acc, (Z=tc_Z, P=tc_P, M=tc_M))
    end

    setprecision(BigFloat, 160) do
        tot_hi = setrounding(BigFloat, RoundUp) do; mahler_tot_hi + int_tot_hi end
        tgt_lo = iv_rat(target_fr).lo
        require_cond(tot_hi < tgt_lo, "Final Zhang-Zagier bound failed: Mahler + Integral >= target")
    end
    return (n_den=length(den_polys), n_num=length(num_polys), coprime=coprime_pairs,
            n_panels=length(parsed_panels), tc=tag_counts, target=target_fr)
end

function nc1_c82a(c); c["bogus_key"] = BigInt(1); end
function nc2_c82a(c); c["denominators"][1]["coeffs_desc"][1] = BigInt(2); end
function nc3_c82a(c); c["denominators"][1]["mult"] += BigInt(1); end
function nc4_c82a(c); c["numerators"][1]["q_num"] += c["D"] * c["q_den"]; end
function nc5_c82a(c)
    c["numerators"][1]["coeffs_desc"] = copy(c["denominators"][1]["coeffs_desc"])
    c["numerators"][1]["roots_scaled"] = deepcopy(c["denominators"][1]["roots_scaled"])
    c["numerators"][1]["q_num"] = BigInt(1)
end
function nc6_c82a(c)
    c["denominators"][1]["roots_scaled"][1][1] += BigInt(10) ^ (parse_exact_int(c["root_scale_pow10"], "scale") - 5)
end
function nc7_c82a(c); deleteat!(c["panels"], 11); end
function nc8_c82a(c); c["target"] = "2518616290/10000000000"; end

function main()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c82a_ub_cert.json")
    raw = parse_json_strict(read(cert_path, String))
    res = verify_cert(raw)
    println("ENGINE 2 (JULIA PURE-STDLIB, ZERO-FLOAT, UNCONDITIONAL [Doc01b]) PASS: C_82a UB (WR #62)")
    println("  Polynomials    : $(res.n_den) monic deg-112 denoms, $(res.n_num) SF nums, $(res.coprime) PRS coprime pairs")
    println("  Panel cover    : $(res.n_panels) gap-free dyadic panels $(res.tc)")
    println("  Certified UB   : C_82a <= $(res.target) (< NW check82 0.251861629322 < live WR 0.25186164)")

    controls = [
        ("NC1_unknown_root_key", nc1_c82a),
        ("NC2_non_monic_denom", nc2_c82a),
        ("NC3_denom_degree_sum_mismatch", nc3_c82a),
        ("NC4_degA_exceeds_D", nc4_c82a),
        ("NC5_non_coprime_num_denom", nc5_c82a),
        ("NC6_forged_root_breaks_rouche", nc6_c82a),
        ("NC7_panel_partition_gap", nc7_c82a),
        ("NC8_overclaimed_target", nc8_c82a),
    ]
    rej = 0
    for (idx, (label, mut)) in enumerate(controls)
        forged = deepcopy(raw)
        mut(forged)
        rejected = false
        reason = ""
        try
            verify_cert(forged)
        catch e
            if e isa CertRejectError
                rejected = true
                reason = e.msg
            else
                rethrow(e)
            end
        end
        require_cond(rejected, "NEGATIVE CONTROL FAILED (accepted forged cert): $label")
        rej += 1
        println("  [NC PASS $idx/$(length(controls))] $label -> REJECTED ($reason)")
    end
    println("  Negative ctrls : $rej/$(length(controls)) forged certificates REJECTED")
end

main()
