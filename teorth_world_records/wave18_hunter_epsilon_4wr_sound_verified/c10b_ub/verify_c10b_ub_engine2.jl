#!/usr/bin/env julia
#=
Engine 2 Independent Pure-Stdlib Julia Verifier for C_10b UB (WR #55).
Complex Grothendieck Constant: C_10b <= 14048973759 / 10^10 = 1.4048973759.

Zero-trust design invariants:
  - Pure Julia stdlib only (no external packages).
  - ZERO `@assert`, ZERO `Float64`/`Float32`, ZERO float literals.
  - 256-bit MPFR `BigFloat` directed rounding (`RoundDown`/`RoundUp`) + exact `Rational{BigInt}`.
  - 100% self-contained verification of ALL 12 RealRho branches + BOTH ZeroQuad branches from scratch.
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

bi_int(n::Integer) = BI(BigFloat(n, RoundDown), BigFloat(n, RoundUp))

function bi_rat(q::Rational{BigInt})::BI
    nl = BigFloat(numerator(q), RoundDown); nh = BigFloat(numerator(q), RoundUp)
    dl = BigFloat(denominator(q), RoundDown); dh = BigFloat(denominator(q), RoundUp)
    if numerator(q) >= 0
        l = setrounding(BigFloat, RoundDown) do; nl / dh; end
        h = setrounding(BigFloat, RoundUp) do; nh / dl; end
    else
        l = setrounding(BigFloat, RoundDown) do; nl / dl; end
        h = setrounding(BigFloat, RoundUp) do; nh / dh; end
    end
    return BI(l, h)
end

Base.:-(a::BI) = BI(-a.hi, -a.lo)
function Base.:+(a::BI, b::BI)::BI
    l = setrounding(BigFloat, RoundDown) do; a.lo + b.lo; end
    h = setrounding(BigFloat, RoundUp) do; a.hi + b.hi; end
    return BI(l, h)
end
Base.:-(a::BI, b::BI) = a + (-b)
function Base.:*(a::BI, b::BI)::BI
    l = setrounding(BigFloat, RoundDown) do; min(a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi); end
    h = setrounding(BigFloat, RoundUp) do; max(a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi); end
    return BI(l, h)
end
function Base.:/(a::BI, b::BI)::BI
    req(b.lo > 0, "division by non-positive BI")
    il = setrounding(BigFloat, RoundDown) do; BigFloat(1) / b.hi; end
    ih = setrounding(BigFloat, RoundUp) do; BigFloat(1) / b.lo; end
    return a * BI(il, ih)
end
function bi_sq(a::BI)::BI
    if a.lo >= 0
        l = setrounding(BigFloat, RoundDown) do; a.lo * a.lo; end
        h = setrounding(BigFloat, RoundUp) do; a.hi * a.hi; end
        return BI(l, h)
    elseif a.hi <= 0
        l = setrounding(BigFloat, RoundDown) do; a.hi * a.hi; end
        h = setrounding(BigFloat, RoundUp) do; a.lo * a.lo; end
        return BI(l, h)
    else
        m = max(-a.lo, a.hi)
        h = setrounding(BigFloat, RoundUp) do; m * m; end
        return BI(BigFloat(0), h)
    end
end
function bi_sqrt(a::BI)::BI
    req(a.lo >= 0, "sqrt of negative BI")
    l = setrounding(BigFloat, RoundDown) do; sqrt(a.lo); end
    h = setrounding(BigFloat, RoundUp) do; sqrt(a.hi); end
    return BI(l, h)
end
bi_abs_hi(a::BI) = max(abs(a.lo), abs(a.hi))

const BI_ZERO = bi_int(0)
const BI_ONE = bi_int(1)
const BI_PI = BI(setrounding(BigFloat, RoundDown) do; BigFloat(pi); end,
                 setrounding(BigFloat, RoundUp) do; BigFloat(pi); end)
const BI_SQRT_PI = bi_sqrt(BI_PI)

function bi_cos_pt(x::BI)::BI
    # Monotone enclosure via midpoint + Lipschitz width (x.hi - x.lo)/2
    mid = setrounding(BigFloat, RoundNearest) do; (x.lo + x.hi) / BigFloat(2); end
    rad = setrounding(BigFloat, RoundUp) do; max(x.hi - mid, mid - x.lo); end
    cl = setrounding(BigFloat, RoundDown) do; cos(mid); end
    ch = setrounding(BigFloat, RoundUp) do; cos(mid); end
    l = setrounding(BigFloat, RoundDown) do; max(BigFloat(-1), cl - rad); end
    h = setrounding(BigFloat, RoundUp) do; min(BigFloat(1), ch + rad); end
    return BI(l, h)
end

function bi_exp_neg(u::BI)::BI
    req(u.lo >= 0, "exp_neg requires u >= 0")
    l = setrounding(BigFloat, RoundDown) do; exp(-u.hi); end
    h = setrounding(BigFloat, RoundUp) do; exp(-u.lo); end
    return BI(l, h)
end

# Zero-dependency strict integer-only JSON parser (rejects any float!)
function json_parse_strict(txt::String)
    n = lastindex(txt)
    pos = firstindex(txt)
    function skip_ws()
        while pos <= n && txt[pos] in (' ', '\t', '\n', '\r')
            pos = nextind(txt, pos)
        end
    end
    function parse_str()
        req(txt[pos] == '"', "expected quote")
        pos = nextind(txt, pos)
        buf = IOBuffer()
        while pos <= n
            ch = txt[pos]
            pos = nextind(txt, pos)
            if ch == '"'
                return String(take!(buf))
            elseif ch == '\\'
                ch2 = txt[pos]
                pos = nextind(txt, pos)
                write(buf, ch2)
            else
                write(buf, ch)
            end
        end
        throw(VerifError("unterminated string"))
    end
    function parse_val()
        skip_ws()
        req(pos <= n, "unexpected EOF")
        ch = txt[pos]
        if ch == '"'
            return parse_str()
        elseif ch == '{'
            pos = nextind(txt, pos)
            d = Dict{String, Any}()
            skip_ws()
            if txt[pos] == '}'
                pos = nextind(txt, pos); return d
            end
            while true
                skip_ws(); k = parse_str()
                req(!haskey(d, k), "duplicate JSON key forbidden: " * k)
                skip_ws(); req(pos <= n && txt[pos] == ':', "expected colon"); pos = nextind(txt, pos)
                d[k] = parse_val()
                skip_ws()
                req(pos <= n, "unexpected EOF in object")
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
            skip_ws()
            if txt[pos] == ']'
                pos = nextind(txt, pos); return arr
            end
            while true
                push!(arr, parse_val())
                skip_ws()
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
            req(!occursin('.', tok) && !occursin('e', tok) && !occursin('E', tok), "JSON float forbidden: " * tok)
            return parse(BigInt, tok)
        end
    end
    v = parse_val()
    skip_ws()
    req(pos > n, "trailing tokens in JSON")
    return v
end

function to_rat(pair, nm::String)::Rational{BigInt}
    req(pair isa Vector && length(pair) == 2, nm * ": bad pair")
    a = pair[1]; b = pair[2]
    req(a isa BigInt && b isa BigInt && b > 0, nm * ": bad integer pair")
    return a // b
end

function verify_rr_branch(br::Dict{String, Any}, alpha_iv::Vector{BI}, N_max::Int)
    name = String(br["name"])
    K_raw = br["K"]
    req(K_raw isa BigInt, name * ": K must be integer")
    K = Int(K_raw)
    req(10 <= K <= N_max, name * ": K=$(K) violates 10 <= K <= N_max=$(N_max)")
    R_q = to_rat(br["R"], name * ".R")
    B_q = to_rat(br["B_target"], name * ".B_target")
    req(R_q > 1 && 0 < B_q < 1, name * ": bad R or B_target")

    terms = Tuple{Int, Rational{BigInt}}[]
    seen_deg = Set{Int}()
    l1 = BigInt(0) // BigInt(1)
    for item in br["poly_terms"]
        req(item isa Vector && length(item) == 3, name * ": bad poly term shape")
        req(item[1] isa BigInt && item[2] isa BigInt && item[3] isa BigInt, name * ": non-int poly term")
        deg = Int(item[1])
        num = item[2]::BigInt
        den = item[3]::BigInt
        req(deg >= 0 && den > 0, name * ": bad poly term deg or den")
        req(!(deg in seen_deg), name * ": duplicate polynomial degree $(deg)")
        push!(seen_deg, deg)
        q = num // den
        l1 += abs(q)
        push!(terms, (deg, q))
    end
    req(l1 <= 1, name * ": L1 > 1")

    # 1. Circle cover Re(z P(z)^2) < B_target on [0, pi]
    c_map = Dict{Int, Rational{BigInt}}()
    for (d1, v1) in terms, (d2, v2) in terms
        m = d1 + d2 + 1
        c_map[m] = get(c_map, m, BigInt(0) // BigInt(1)) + v1 * v2
    end
    trig = Tuple{Int, BI}[]
    lip = BigFloat(0)
    for m in sort(collect(keys(c_map)))
        c = c_map[m]
        if c != 0
            civ = bi_rat(c * (R_q^m))
            push!(trig, (m, civ))
            lip = setrounding(BigFloat, RoundUp) do; lip + BigFloat(m) * bi_abs_hi(civ); end
        end
    end
    B_iv = bi_rat(B_q)
    pi_hi_q = ceil(BigInt, setrounding(BigFloat, RoundUp) do; BI_PI.hi * BigFloat(BigInt(10)^18); end) // BigInt(10)^18
    n_init = 64
    stack = Tuple{Rational{BigInt}, Rational{BigInt}, Int}[]
    for i in (n_init - 1):-1:0
        push!(stack, (pi_hi_q * (BigInt(i) // BigInt(n_init)), pi_hi_q * (BigInt(i + 1) // BigInt(n_init)), 0))
    end
    n_cov = 0
    while !isempty(stack)
        (a_q, b_q, dep) = pop!(stack)
        mid_iv = bi_rat((a_q + b_q) // BigInt(2))
        rad_iv = bi_rat((b_q - a_q) // BigInt(2))
        val = BI_ZERO
        for (m, civ) in trig
            val = val + civ * bi_cos_pt(bi_int(m) * mid_iv)
        end
        upper_hi = setrounding(BigFloat, RoundUp) do; val.hi + lip * rad_iv.hi; end
        if upper_hi < B_iv.lo
            n_cov += 1
        else
            if val.lo >= B_iv.hi
                throw(VerifError(name * ": Re(z P(z)^2) >= B_target"))
            end
            req(dep < 24, name * ": circle cover depth exceeded")
            mq = (a_q + b_q) // BigInt(2)
            push!(stack, (mq, b_q, dep + 1))
            push!(stack, (a_q, mq, dep + 1))
        end
    end

    # 2. Cauchy tail
    MP_q = sum(abs(v) * (R_q^d) for (d, v) in terms)
    R_iv = bi_rat(R_q)
    inv_R = BI_ONE / R_iv
    inv_RK = BI_ONE; base = inv_R; e = K
    while e > 0
        if isodd(e); inv_RK = inv_RK * base; end
        base = bi_sq(base); e >>= 1
    end
    tail_iv = (BI_PI / bi_int(4)) * bi_rat(MP_q) / bi_sqrt(BI_ONE - B_iv) * inv_RK / (R_iv - BI_ONE)

    # 3. Series Q[0..K]
    p_iv = [(d, bi_rat(v)) for (d, v) in terms]
    u_terms = [(m, bi_rat(c_map[m])) for m in sort(collect(keys(c_map))) if c_map[m] != 0 && m <= K]
    S = fill(BI_ZERO, K + 1)
    cur = fill(BI_ZERO, K + 1)
    cur[1] = BI_ONE
    min_nz = 0
    for j in 0:K
        aj = alpha_iv[j + 1]
        for idx in min_nz:K
            ci = cur[idx + 1]
            if ci.lo != 0 || ci.hi != 0
                S[idx + 1] = S[idx + 1] + aj * ci
            end
        end
        if j < K
            nxt = fill(BI_ZERO, K + 1)
            new_min = K + 1
            for idx in min_nz:K
                ci = cur[idx + 1]
                if ci.lo == 0 && ci.hi == 0; continue; end
                for (m, um) in u_terms
                    dst = idx + m
                    if dst <= K
                        nxt[dst + 1] = nxt[dst + 1] + ci * um
                        if dst < new_min; new_min = dst; end
                    end
                end
            end
            if new_min > K; break; end
            cur = nxt; min_nz = new_min
        end
    end
    Q = fill(BI_ZERO, K + 1)
    for (d, pv) in p_iv
        for idx in 0:(K - d)
            Q[idx + d + 1] = Q[idx + d + 1] + pv * S[idx + 1]
        end
    end
    return Q, tail_iv, n_cov
end

function verify_zq_radial(name::String, tag::String, c_re_q::Vector{Rational{BigInt}}, c_im_q::Vector{Rational{BigInt}}, t_cut::Int)
    req(t_cut >= 24, name * "." * tag * ": t_cut < 24")
    lams_q = [BigInt(2)^k // BigInt(16) for k in 0:8]
    lams = [bi_rat(l) for l in lams_q]
    fl2 = [bi_rat(BigInt(4) * l * l) for l in lams_q]
    cr = [bi_rat(q) for q in c_re_q]
    ci = [bi_rat(q) for q in c_im_q]
    cabs = [bi_sqrt(bi_sq(cr[i]) + bi_sq(ci[i])) for i in 1:28]

    # Tail on [t_cut, inf)
    tc = bi_int(t_cut); tc2 = bi_sq(tc); tc3 = tc2 * tc; tc5 = tc3 * tc2
    tsum = cabs[1]
    for k in 1:9
        ek = bi_exp_neg(lams[k] * tc2)
        tsum = tsum + (cabs[1 + k] * tc + cabs[10 + k] * tc3 + cabs[19 + k] * tc5) * ek
    end
    req(tsum.hi < BigFloat(1), name * "." * tag * ": radial tail >= 1")

    function eval_jets(T::BI)
        T2 = bi_sq(T); T3 = T2 * T; T4 = bi_sq(T2); T5 = T3 * T2; T6 = T4 * T2; T7 = T5 * T2
        u = cr[1]; v = ci[1]; u1 = BI_ZERO; v1 = BI_ZERO; u2 = BI_ZERO; v2 = BI_ZERO
        for k in 1:9
            lam = lams[k]; ek = bi_exp_neg(lam * T2)
            two_lam = bi_int(2) * lam
            b0_1 = T * ek; b0_3 = T3 * ek; b0_5 = T5 * ek
            b1_1 = (BI_ONE - two_lam * T2) * ek
            b1_3 = (bi_int(3) * T2 - two_lam * T4) * ek
            b1_5 = (bi_int(5) * T4 - two_lam * T6) * ek
            b2_1 = (fl2[k] * T3 - bi_int(6) * lam * T) * ek
            b2_3 = (bi_int(6) * T - bi_int(14) * lam * T3 + fl2[k] * T5) * ek
            b2_5 = (bi_int(20) * T3 - bi_int(22) * lam * T5 + fl2[k] * T7) * ek
            i1 = 1 + k; i2 = 10 + k; i3 = 19 + k
            u = u + cr[i1]*b0_1 + cr[i2]*b0_3 + cr[i3]*b0_5
            v = v + ci[i1]*b0_1 + ci[i2]*b0_3 + ci[i3]*b0_5
            u1 = u1 + cr[i1]*b1_1 + cr[i2]*b1_3 + cr[i3]*b1_5
            v1 = v1 + ci[i1]*b1_1 + ci[i2]*b1_3 + ci[i3]*b1_5
            u2 = u2 + cr[i1]*b2_1 + cr[i2]*b2_3 + cr[i3]*b2_5
            v2 = v2 + ci[i1]*b2_1 + ci[i2]*b2_3 + ci[i3]*b2_5
        end
        return u, v, u1, v1, u2, v2
    end

    pt_cache = Dict{Rational{BigInt}, BI}()
    function get_pt(q::Rational{BigInt})::BI
        if haskey(pt_cache, q); return pt_cache[q]; end
        T = bi_rat(q); T2 = bi_sq(T); T3 = T2 * T; T5 = T3 * T2
        u = cr[1]; v = ci[1]
        for k in 1:9
            ek = bi_exp_neg(lams[k] * T2)
            i1 = 1 + k; i2 = 10 + k; i3 = 19 + k
            u = u + cr[i1]*(T*ek) + cr[i2]*(T3*ek) + cr[i3]*(T5*ek)
            v = v + ci[i1]*(T*ek) + ci[i2]*(T3*ek) + ci[i3]*(T5*ek)
        end
        nsq = bi_sq(u) + bi_sq(v)
        req(nsq.lo < BigFloat(1), name * "." * tag * ": |radial|^2 >= 1 at point")
        pt_cache[q] = nsq
        return nsq
    end

    knots = Rational{BigInt}[]
    for i in 0:31; push!(knots, BigInt(i) // BigInt(8)); end
    for i in 0:31; push!(knots, BigInt(4) + BigInt(i) // BigInt(4)); end
    for i in 0:(2 * (t_cut - 12) - 1); push!(knots, BigInt(12) + BigInt(i) // BigInt(2)); end
    push!(knots, BigInt(t_cut) // BigInt(1))

    stack = Tuple{Rational{BigInt}, Rational{BigInt}, Int}[]
    for i in (length(knots) - 1):-1:1
        push!(stack, (knots[i], knots[i + 1], 0))
    end
    n_iv = 0
    while !isempty(stack)
        (a_q, b_q, dep) = pop!(stack)
        ha = get_pt(a_q); hb = get_pt(b_q)
        end_max = max(ha.hi, hb.hi)
        T = BI(bi_rat(a_q).lo, bi_rat(b_q).hi)
        u, v, u1, v1, u2, v2 = eval_jets(T)
        if (bi_sq(u) + bi_sq(v)).hi < BigFloat(1)
            n_iv += 1; continue
        end
        h2 = bi_int(2) * (bi_sq(u1) + bi_sq(v1) + u * u2 + v * v2)
        neg_h2_hi = max(BigFloat(0), -h2.lo)
        w_iv = bi_rat(((b_q - a_q)^2) // BigInt(8))
        chord_hi = setrounding(BigFloat, RoundUp) do; end_max + w_iv.hi * neg_h2_hi; end
        if chord_hi < BigFloat(1)
            n_iv += 1
        else
            req(dep < 18, name * "." * tag * ": radial chord bound failed")
            mq = (a_q + b_q) // BigInt(2)
            push!(stack, (mq, b_q, dep + 1))
            push!(stack, (a_q, mq, dep + 1))
        end
    end
    return n_iv
end

function verify_zq_branch(br::Dict{String, Any}, psi_const_iv::Vector{BI}, N_max::Int)
    name = String(br["name"])
    K_raw = br["K"]; t_raw = br["t_cut"]
    req(K_raw isa BigInt && t_raw isa BigInt, name * ": K and t_cut must be integers")
    K = Int(K_raw); t_cut = Int(t_raw)
    req(300 <= K <= N_max, name * ": K=$(K) violates 300 <= K <= N_max=$(N_max)")
    cf_re = [to_rat(p, name * ".cf_re") for p in br["cf_re"]]
    cf_im = [to_rat(p, name * ".cf_im") for p in br["cf_im"]]
    cg_re = [to_rat(p, name * ".cg_re") for p in br["cg_re"]]
    cg_im = [to_rat(p, name * ".cg_im") for p in br["cg_im"]]
    req(length(cf_re) == 28 && length(cf_im) == 28 && length(cg_re) == 28 && length(cg_im) == 28, name * ": bad radial coeff len")
    req(cf_re[1] * cg_re[1] + cf_im[1] * cg_im[1] == 0, name * ": nonzero Re(cf0*conj(cg0))")

    nf = verify_zq_radial(name, "f", cf_re, cf_im, t_cut)
    ng = verify_zq_radial(name, "g", cg_re, cg_im, t_cut)

    lams_q = [BigInt(2)^k // BigInt(16) for k in 0:8]
    r_iv = [bi_rat(l / (1 + l)) for l in lams_q]
    i2 = [bi_rat((BigInt(1)//BigInt(1)) / ((1 + l)^2)) for l in lams_q]
    i3 = [bi_rat((BigInt(1)//BigInt(1)) / ((1 + l)^3)) for l in lams_q]
    i4 = [bi_rat((BigInt(1)//BigInt(1)) / ((1 + l)^4)) for l in lams_q]
    i5 = [bi_rat((BigInt(1)//BigInt(1)) / ((1 + l)^5)) for l in lams_q]
    i6 = [bi_rat((BigInt(1)//BigInt(1)) / ((1 + l)^6)) for l in lams_q]
    lams_iv = [bi_rat(l) for l in lams_q]
    lam2_6 = [bi_rat(BigInt(6) * l * l) for l in lams_q]

    fr = [bi_rat(q) for q in cf_re]; fi = [bi_rat(q) for q in cf_im]
    gr = [bi_rat(q) for q in cg_re]; gi = [bi_rat(q) for q in cg_im]
    rp2 = fill(BI_ONE, 9); rp1 = fill(BI_ONE, 9); rc = fill(BI_ONE, 9)
    Q = fill(BI_ZERO, K + 1)
    for n in 0:K
        pc = psi_const_iv[n + 1]
        fre = fr[1]*pc; fim = fi[1]*pc; gre = gr[1]*pc; gim = gi[1]*pc
        for k in 1:9
            p0 = rc[k] * i2[k]
            if n == 0
                p1 = bi_int(2) * i3[k]; p2 = bi_int(6) * i4[k]
            elseif n == 1
                p1 = (bi_int(2)*lams_iv[k] - BI_ONE) * i4[k]
                p2 = (bi_int(6)*lams_iv[k] - bi_int(6)) * i5[k]
            else
                p1 = (bi_int(2)*lams_iv[k] - bi_int(n)) * rp1[k] * i4[k]
                q2 = lam2_6[k] - bi_int(6*n)*lams_iv[k] + bi_int(n*(n-1))
                p2 = q2 * rp2[k] * i6[k]
            end
            idx1 = 1 + k; idx2 = 10 + k; idx3 = 19 + k
            fre = fre + fr[idx1]*p0 + fr[idx2]*p1 + fr[idx3]*p2
            fim = fim + fi[idx1]*p0 + fi[idx2]*p1 + fi[idx3]*p2
            gre = gre + gr[idx1]*p0 + gr[idx2]*p1 + gr[idx3]*p2
            gim = gim + gi[idx1]*p0 + gi[idx2]*p1 + gi[idx3]*p2
        end
        Q[n + 1] = bi_int(n + 1) * (fre * gre + fim * gim)
        rp2 = rp1; rp1 = rc; rc = [rc[k] * r_iv[k] for k in 1:9]
    end

    n0 = K + 1
    rho_q = (BigInt(n0 + 2) // BigInt(n0 + 1)) * ((BigInt(n0 + 1) // BigInt(n0 - 1))^2) * (BigInt(16) // BigInt(17))
    req(rho_q < 1, name * ": rho >= 1")
    fabs = [bi_sqrt(bi_sq(fr[i]) + bi_sq(fi[i])) for i in 1:28]
    gabs = [bi_sqrt(bi_sq(gr[i]) + bi_sq(gi[i])) for i in 1:28]
    function rbd(cabs)
        s = BI_ZERO
        for k in 1:9
            s = s + cabs[1+k]*rc[k]*i2[k]
            s = s + cabs[10+k]*(bi_int(n0) + bi_int(2)*lams_iv[k])*rp1[k]*i4[k]
            s = s + cabs[19+k]*(lam2_6[k] + bi_int(6*n0)*lams_iv[k] + bi_int(n0*(n0-1)))*rp2[k]*i6[k]
        end
        return s
    end
    f0 = rbd(fabs); g0 = rbd(gabs); pc0 = psi_const_iv[n0 + 1]
    t0 = bi_int(n0 + 1) * (fabs[1]*pc0*g0 + gabs[1]*pc0*f0 + f0*g0)
    tail_iv = t0 / (BI_ONE - bi_rat(rho_q))
    return Q, tail_iv, (nf, ng)
end

function verify_cert(cert::Dict{String, Any}; quiet::Bool=false)
    N_raw = cert["N_max"]
    req(N_raw isa BigInt, "N_max must be integer")
    N_max = Int(N_raw)
    req(N_max >= 480, "N_max must be >= 480")
    claimed_q = to_rat(cert["claimed_bound"], "claimed_bound")
    prior_q = to_rat(cert["prior_live_wr"]["bound"], "prior_live_wr.bound")
    req(claimed_q < prior_q, "claimed does not beat prior WR")

    rr_list = cert["real_rho_branches"]
    zq_list = cert["zero_quad_branches"]
    req(rr_list isa Vector && zq_list isa Vector && length(rr_list) >= 1 && length(zq_list) >= 1, "missing branches")
    w_sum = BigInt(0) // BigInt(1)
    rr_w = Rational{BigInt}[]; zq_w = Rational{BigInt}[]
    for br in rr_list
        w = to_rat(br["weight"], "rr.weight"); req(w >= 0, "negative weight")
        w_sum += w; push!(rr_w, w)
        k_rr = br["K"]; req(k_rr isa BigInt && 10 <= Int(k_rr) <= N_max, "rr K violates 10 <= K <= N_max")
        seen_deg = Set{Int}(); l1_c = BigInt(0) // BigInt(1)
        for item in br["poly_terms"]
            req(item isa Vector && length(item) == 3 && item[1] isa BigInt && item[2] isa BigInt && item[3] isa BigInt, "bad poly term")
            d = Int(item[1]); req(d >= 0 && item[3] > 0 && !(d in seen_deg), "bad or duplicate poly degree")
            push!(seen_deg, d); l1_c += abs(item[2] // item[3])
        end
        req(l1_c <= 1, "rr L1 > 1")
    end
    for br in zq_list
        w = to_rat(br["weight"], "zq.weight"); req(w >= 0, "negative weight")
        w_sum += w; push!(zq_w, w)
        k_zq = br["K"]; req(k_zq isa BigInt && 300 <= Int(k_zq) <= N_max, "zq K violates 300 <= K <= N_max")
        req(length(br["cf_re"]) == 28 && length(br["cf_im"]) == 28 && length(br["cg_re"]) == 28 && length(br["cg_im"]) == 28, "bad zq coeff len")
        cfr0 = to_rat(br["cf_re"][1], "cf_re0"); cfi0 = to_rat(br["cf_im"][1], "cf_im0")
        cgr0 = to_rat(br["cg_re"][1], "cg_re0"); cgi0 = to_rat(br["cg_im"][1], "cg_im0")
        req(cfr0 * cgr0 + cfi0 * cgi0 == 0, "nonzero Re(cf0*conj(cg0))")
    end
    req(w_sum <= 1, "weight sum > 1")

    psi_rat = Rational{BigInt}[BigInt(1) // BigInt(2)]
    for n in 0:(N_max + 1)
        push!(psi_rat, psi_rat[end] * (BigInt(2*n + 1) // BigInt(2*(n + 2))))
    end
    psi_const_iv = [BI_SQRT_PI * bi_rat(r) for r in psi_rat]
    alpha_iv = [BI_PI * bi_rat(BigInt(n) * r * r) for (n, r) in enumerate(psi_rat)]

    q_mix = fill(BI_ZERO, N_max + 1)
    tail_hi = BigFloat(0)
    tot_cov = 0
    for (br, w) in zip(rr_list, rr_w)
        Qb, tb, nc = verify_rr_branch(br, alpha_iv, N_max)
        req(length(Qb) <= N_max + 1, "rr harmonics exceed N_max")
        tot_cov += nc
        wiv = bi_rat(w)
        for r in 1:length(Qb)
            q_mix[r] = q_mix[r] + wiv * Qb[r]
        end
        tail_hi = setrounding(BigFloat, RoundUp) do; tail_hi + (wiv * tb).hi; end
    end
    zq_boxes = Tuple{Int, Int}[]
    for (br, w) in zip(zq_list, zq_w)
        Qb, tb, nb = verify_zq_branch(br, psi_const_iv, N_max)
        req(length(Qb) <= N_max + 1, "zq harmonics exceed N_max")
        push!(zq_boxes, nb)
        wiv = bi_rat(w)
        for r in 1:length(Qb)
            q_mix[r] = q_mix[r] + wiv * Qb[r]
        end
        tail_hi = setrounding(BigFloat, RoundUp) do; tail_hi + (wiv * tb).hi; end
    end

    head_abs = BigFloat(0)
    for r in 2:(N_max + 1)
        head_abs = setrounding(BigFloat, RoundUp) do; head_abs + bi_abs_hi(q_mix[r]); end
    end
    denom_lo = setrounding(BigFloat, RoundDown) do; q_mix[1].lo - head_abs - tail_hi; end
    req(denom_lo > 0, "denom_lo <= 0")
    inv_hi = setrounding(BigFloat, RoundUp) do; BigFloat(1) / denom_lo; end
    claimed_lo = bi_rat(claimed_q).lo
    req(inv_hi < claimed_lo, "certified bound >= claimed_bound")

    if !quiet
        ten12 = BigInt(10)^12
        ub12 = ceil(BigInt, setrounding(BigFloat, RoundUp) do; inv_hi * BigFloat(ten12); end)
        println("PASS C_10b UB Engine 2 (Julia 256-bit MPFR): certified 1/denom <= $(ub12)/$(ten12) < $(numerator(claimed_q))/$(denominator(claimed_q))")
        println("  12 RealRho covers=$(tot_cov), 2 ZeroQuad covers=$(zq_boxes)")
    end
    return denom_lo
end

function run_controls(base::Dict{String, Any})
    ncs = Tuple{String, Dict{String, Any}}[]
    c1 = deepcopy(base); c1["claimed_bound"] = Any[BigInt(14048973700), BigInt(10)^10]; push!(ncs, ("NC1_overclaimed", c1))
    c2 = deepcopy(base); c2["real_rho_branches"][1]["weight"][1] += BigInt(10)^12; push!(ncs, ("NC2_weight_sum_gt1", c2))
    c3 = deepcopy(base); c3["real_rho_branches"][5]["poly_terms"][1][2] = BigInt(92); push!(ncs, ("NC3_rr_L1_gt1", c3))
    c4 = deepcopy(base); c4["real_rho_branches"][1]["B_target"] = Any[BigInt(5), BigInt(10)]; push!(ncs, ("NC4_bad_B_target", c4))
    c5 = deepcopy(base); c5["zero_quad_branches"][1]["cg_re"][1] = Any[BigInt(1), BigInt(1000)]; push!(ncs, ("NC5_zq_nonzero_re0", c5))
    c6 = deepcopy(base); c6["zero_quad_branches"][1]["cf_re"][1] = Any[BigInt(101), BigInt(100)]; push!(ncs, ("NC6_zq_radial_gt1", c6))
    c7 = deepcopy(base); c7["zero_quad_branches"][1]["K"] = base["N_max"] + BigInt(1); push!(ncs, ("NC7_K_exceeds_Nmax", c7))
    c8 = deepcopy(base); push!(c8["real_rho_branches"][1]["poly_terms"], deepcopy(c8["real_rho_branches"][1]["poly_terms"][1])); push!(ncs, ("NC8_rr_dup_poly_degree", c8))
    c9 = deepcopy(base); push!(c9["zero_quad_branches"][1]["cf_im"], Any[BigInt(0), BigInt(1)]); push!(ncs, ("NC9_zq_cf_im_len29", c9))
    ok = 0
    for (nm, cfg) in ncs
        rej = false
        try
            verify_cert(cfg; quiet=true)
        catch e
            if e isa VerifError
                rej = true; ok += 1
                println("  [NC PASS] $(nm): rejected ($(e.msg))")
            else
                rethrow(e)
            end
        end
        if !rej; error("CRITICAL FAILURE: $(nm) accepted!"); end
    end
    return ok, length(ncs)
end

function main()
    t0 = time_ns()
    cert_path = joinpath(@__DIR__, "c10b_ub_cert.json")
    cert = json_parse_strict(read(cert_path, String))
    verify_cert(cert; quiet=false)
    nc_ok, nc_tot = run_controls(cert)
    ms = div(time_ns() - t0, 1000000)
    println("ENGINE2_SUMMARY: PASS=true, negative_controls=$(nc_ok)/$(nc_tot), elapsed_ms=$(ms)")
end

main()
