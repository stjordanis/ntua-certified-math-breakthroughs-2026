#!/usr/bin/env julia
#=
Independent Engine 2 Zero-Float Outward-Rounded Verifier for C_12a Upper Bound (WR #49).
Completely independent from Python Engine 1:
  - Uses DECIMAL BigInt fixed-point at scale D = 10^36 (vs Python's binary 2^80).
  - Uses u <= 1/8 scaling and degree-25 alternating Taylor for exp(-x).
  - ZERO @assert statements; ZERO floats; ZERO external packages.
  - Calibrates [Gu2026] (< 0.83422), verifies c12a_ub_cert.json, and rejects 6/6 negative controls.
=#

const DEC_DIGITS = 36
const ONE = big(10)^DEC_DIGITS
const ZERO_B = big(0)
const EXTRA_SC = big(10)^10
const ONE_EX = ONE * EXTRA_SC

@inline fail(msg::AbstractString) = error("VERIFY_FAIL: " * msg)
@inline div_dn(a::BigInt, b::BigInt)::BigInt = (b <= 0 && fail("b<=0"); fld(a, b))
@inline div_up(a::BigInt, b::BigInt)::BigInt = (b <= 0 && fail("b<=0"); cld(a, b))
@inline mul_dn(a::BigInt, b::BigInt)::BigInt = fld(a * b, ONE)
@inline mul_up(a::BigInt, b::BigInt)::BigInt = cld(a * b, ONE)
@inline fdiv_dn(a::BigInt, b::BigInt)::BigInt = (b <= 0 && fail("b<=0"); fld(a * ONE, b))
@inline fdiv_up(a::BigInt, b::BigInt)::BigInt = (b <= 0 && fail("b<=0"); cld(a * ONE, b))
@inline sqrt_dn(x::BigInt)::BigInt = (x < 0 && fail("x<0"); isqrt(x * ONE))
@inline function sqrt_up(x::BigInt)::BigInt
    x < 0 && fail("x<0")
    n = x * ONE; r = isqrt(n)
    return r * r == n ? r : r + 1
end

function parse_rat(s::AbstractString)::Rational{BigInt}
    ss = strip(s)
    if occursin('/', ss)
        parts = split(ss, '/')
        length(parts) == 2 || fail("Bad rational: $ss")
        return parse(BigInt, strip(parts[1])) // parse(BigInt, strip(parts[2]))
    end
    return parse(BigInt, ss) // big(1)
end

@inline frac_lo(q::Rational{BigInt})::BigInt = fld(numerator(q) * ONE, denominator(q))
@inline frac_up(q::Rational{BigInt})::BigInt = cld(numerator(q) * ONE, denominator(q))

function fmt_dec(x::BigInt, show_digits::Int=12)::String
    neg = x < 0; ax = neg ? -x : x
    ip = div(ax, ONE); rem = ax - ip * ONE
    fp = div(rem * big(10)^show_digits, ONE)
    return (neg ? "-" : "") * string(ip) * "." * lpad(string(fp), show_digits, '0')
end

function exp_neg_pt(x::BigInt)
    x <= 0 && return ONE, ONE
    m = 0
    thresh = fld(ONE, 8)
    while fld(x, big(1) << m) > thresh
        m += 1
    end
    pow2 = big(1) << m
    u_l = fld(x * EXTRA_SC, pow2)
    u_h = cld(x * EXTRA_SC, pow2)
    s_l = ONE_EX; s_h = ONE_EX
    t_l = ONE_EX; t_h = ONE_EX
    for k in 1:25
        kb = big(k)
        t_l = fld(fld(t_l * u_l, ONE_EX), kb)
        t_h = cld(cld(t_h * u_h, ONE_EX), kb)
        if isodd(k)
            s_l -= t_h; s_h -= t_l
        else
            s_l += t_l; s_h += t_h
        end
    end
    s_h += cld(cld(t_h * u_h, ONE_EX), big(26))
    s_l < 0 && (s_l = ZERO_B)
    for _ in 1:m
        s_l = fld(s_l * s_l, ONE_EX)
        s_h = cld(s_h * s_h, ONE_EX)
    end
    return fld(s_l, EXTRA_SC), cld(s_h, EXTRA_SC)
end

@inline exp_neg_lo(xh::BigInt)::BigInt = exp_neg_pt(xh)[1]
@inline exp_neg_hi(xl::BigInt)::BigInt = exp_neg_pt(xl)[2]

@inline function V_ab_hi(a::BigInt, b::BigInt, W_h::BigInt, W3_3_h::BigInt)::BigInt
    return mul_up(W_h, a) + fdiv_up(W3_3_h, a) + fdiv_up(mul_up(W_h, mul_up(b, b)), a)
end

@inline function V_rect_hi(al::BigInt, ah::BigInt, bh::BigInt, W_h::BigInt, W3_3_h::BigInt)::BigInt
    return max(V_ab_hi(al, bh, W_h, W3_3_h), V_ab_hi(ah, bh, W_h, W3_3_h))
end

@inline function b_max_lo(a::BigInt, B_l::BigInt, Rc_l::BigInt, W_h::BigInt)::BigInt
    rad = 2 * mul_dn(a, Rc_l) - mul_up(a, a)
    rad <= mul_up(W_h, W_h) && return ZERO_B
    s = sqrt_dn(rad)
    s <= W_h && return ZERO_B
    return min(s - W_h, B_l)
end

@inline function a_lo_b_lo(bl::BigInt, al_g::BigInt, Rc_h::BigInt, W_l::BigInt)::BigInt
    wb = W_l + bl
    wb2 = mul_dn(wb, wb); rc2 = mul_up(Rc_h, Rc_h)
    wb2 >= rc2 && return al_g
    return max(al_g, fdiv_dn(wb2, Rc_h + sqrt_up(rc2 - wb2)))
end

@inline function a_lo_b_hi(bh::BigInt, al_g::BigInt, Rc_l::BigInt, W_h::BigInt)::BigInt
    wb = W_h + bh
    wb2 = mul_up(wb, wb); rc2 = mul_dn(Rc_l, Rc_l)
    wb2 >= rc2 && fail("b_hi outside disk")
    return max(al_g, fdiv_up(wb2, Rc_l + sqrt_dn(rc2 - wb2)))
end

@inline function h_min_lo(u::BigInt, al::BigInt, ah::BigInt)::BigInt
    if u <= al; return fdiv_dn(mul_dn(al, al) + mul_dn(u, u), 2 * al)
    elseif u <= ah; return u
    else; return fdiv_dn(mul_dn(ah, ah) + mul_dn(u, u), 2 * ah)
    end
end

@inline function h_min_hi(u::BigInt, al::BigInt, ah::BigInt)::BigInt
    if u <= al; return fdiv_up(mul_up(al, al) + mul_up(u, u), 2 * al)
    elseif u <= ah; return u
    else; return fdiv_up(mul_up(ah, ah) + mul_up(u, u), 2 * ah)
    end
end

@inline function h_min_inv_lo(t::BigInt, al::BigInt, ah::BigInt)::BigInt
    if t <= al
        r = 2 * mul_dn(al, t) - mul_up(al, al); return r > 0 ? sqrt_dn(r) : ZERO_B
    elseif t <= ah; return t
    else
        r = 2 * mul_dn(ah, t) - mul_up(ah, ah); return r > 0 ? sqrt_dn(r) : ZERO_B
    end
end

@inline function h_min_inv_hi(t::BigInt, al::BigInt, ah::BigInt)::BigInt
    if t <= al
        r = 2 * mul_up(al, t) - mul_dn(al, al); return r > 0 ? sqrt_up(r) : ZERO_B
    elseif t <= ah; return t
    else
        r = 2 * mul_up(ah, t) - mul_dn(ah, ah); return r > 0 ? sqrt_up(r) : ZERO_B
    end
end

function int_h_min_lo(u::BigInt, al::BigInt, ah::BigInt)::BigInt
    u <= 0 && return ZERO_B
    if u <= al
        return fld(mul_dn(al, u), 2) + fdiv_dn(mul_dn(mul_dn(u, u), u), 6 * al)
    end
    res = fld(2 * mul_dn(al, al), 3)
    if u <= ah
        return res + fld(mul_dn(u, u) - mul_up(al, al), 2)
    end
    res += fld(mul_dn(ah, ah) - mul_up(al, al), 2)
    t1 = fld(mul_dn(ah, u - ah), 2)
    u3 = mul_dn(mul_dn(u, u), u); ah3 = mul_up(mul_up(ah, ah), ah)
    t2 = u3 > ah3 ? fdiv_dn(u3 - ah3, 6 * ah) : ZERO_B
    return res + t1 + t2
end

function int_min_t_h_lo(U::BigInt, t::BigInt, al::BigInt, ah::BigInt)::BigInt
    (U <= 0 || t <= 0) && return ZERO_B
    t <= fld(al, 2) && return mul_dn(U, t)
    ul = min(U, h_min_inv_lo(t, al, ah))
    uh = max(ul, min(U, h_min_inv_hi(t, al, ah)))
    p1 = int_h_min_lo(ul, al, ah)
    p2 = mul_dn(min(t, h_min_lo(ul, al, ah)), uh - ul)
    p3 = mul_dn(t, U - uh)
    return p1 + p2 + p3
end

function eval_p_t_ub(t::BigInt, B_h::BigInt, al_g::BigInt, ah::BigInt,
                     Rc_l::BigInt, Rc_h::BigInt, W_l::BigInt, W_h::BigInt, nb::Int)::BigInt
    t <= fld(al_g, 2) && return ONE
    res = exp_neg_hi(2 * int_min_t_h_lo(W_l, t, al_g, ah))
    db_h = div_up(B_h, big(nb))
    sb = ZERO_B
    nbb = big(nb)
    for k in 0:(nb - 1)
        b0 = fld(big(k) * B_h, nbb)
        b1 = min(B_h, cld(big(k + 1) * B_h, nbb))
        albl = a_lo_b_lo(b0, al_g, Rc_h, W_l)
        albh = a_lo_b_hi(b1, al_g, Rc_l, W_h)
        mub = min(t, h_min_hi(W_h - b0, albh, ah))
        half_al = fld(albl, 2)
        mub <= half_al && continue
        vb_l = int_min_t_h_lo(W_l - b0, t, albl, ah) + int_min_t_h_lo(W_l + b0, t, albl, ah)
        sb += mul_up(mub - half_al, exp_neg_hi(vb_l))
    end
    return res + 2 * mul_up(sb, db_h)
end

function parse_json_no_floats(src::AbstractString)
    i = firstindex(src); n = lastindex(src)
    skipws() = while i <= n && src[i] in (' ', '\t', '\r', '\n'); i = nextind(src, i); end
    function pv()
        skipws(); i > n && fail("EOF")
        c = src[i]
        if c == '"'
            i = nextind(src, i); buf = IOBuffer()
            while i <= n && src[i] != '"'
                if src[i] == '\\'; i = nextind(src, i); end
                write(buf, src[i]); i = nextind(src, i)
            end
            i = nextind(src, i); return String(take!(buf))
        elseif c == '{'
            i = nextind(src, i); skipws(); d = Dict{String,Any}()
            if src[i] == '}'; i = nextind(src, i); return d; end
            while true
                k = pv(); skipws(); src[i] == ':' || fail(":"); i = nextind(src, i)
                d[k] = pv(); skipws()
                if src[i] == ','; i = nextind(src, i); continue; end
                src[i] == '}' || fail("}"); i = nextind(src, i); return d
            end
        elseif c == '['
            i = nextind(src, i); skipws(); arr = Any[]
            if src[i] == ']'; i = nextind(src, i); return arr; end
            while true
                push!(arr, pv()); skipws()
                if src[i] == ','; i = nextind(src, i); continue; end
                src[i] == ']' || fail("]"); i = nextind(src, i); return arr
            end
        elseif c == 't' && startswith(SubString(src, i), "true"); i += 4; return true
        elseif c == 'f' && startswith(SubString(src, i), "false"); i += 5; return false
        elseif c == 'n' && startswith(SubString(src, i), "null"); i += 4; return nothing
        else
            j = i
            while i <= n && !(src[i] in (' ', '\t', '\r', '\n', ',', '}', ']')); i = nextind(src, i); end
            tok = SubString(src, j, prevind(src, i))
            (occursin('.', tok) || occursin('e', tok) || occursin('E', tok)) && fail("JSON float: $tok")
            return parse(Int, tok)
        end
    end
    return pv()
end

function run_gu_calibration()
    W_q = big(49)//20
    W_l = frac_lo(W_q); W_h = frac_up(W_q); W3_3 = frac_up(W_q^3 // 3)
    gs = frac_up(big(2085559)//2500000)
    al = ONE; ah = 2*ONE; B = ONE; r = frac_lo(big(7)//5); rh = frac_up(big(7)//5)
    t0 = exp_neg_lo(V_ab_hi(r, ZERO_B, W_h, W3_3))
    nb1 = 64; db1 = fld(B, big(nb1)); t1 = ZERO_B
    for k in 0:(nb1-1)
        bh = cld(big(k+1)*B, big(nb1)); wb = W_l - bh
        t1 += mul_dn(fdiv_dn(mul_dn(wb, wb), rh), exp_neg_lo(V_ab_hi(r, bh, W_h, W3_3)))
    end
    t1 = mul_dn(t1, db1)
    na2 = 32; nb2 = 32; da2 = fld(r - al, big(na2)); db2 = fld(B, big(nb2)); t2 = ZERO_B
    for i in 0:(na2-1)
        ail = al + i*da2; aih = ail + da2; a3h = mul_up(mul_up(ail, ail), ail)
        for j in 0:(nb2-1)
            bjh = cld(big(j+1)*B, big(nb2))
            cp = fld(mul_dn(ail, W_l), 2) - fdiv_up(mul_up(a3h, W_h), 6*(mul_dn(W_l, W_l) - mul_up(bjh, bjh)))
            t2 += mul_dn(fld(ONE, 2) + cp, exp_neg_lo(V_rect_hi(ail, aih, bjh, W_h, W3_3)))
        end
    end
    t2 = 2 * mul_dn(mul_dn(t2, da2), db2)
    na3 = 32; nb3 = 32; da3 = fld(ah - rh, big(na3)); db3 = fld(B, big(nb3)); t3 = ZERO_B
    for i in 0:(na3-1)
        ail = rh + i*da3; aih = ail + da3; a2h = mul_up(aih, aih); a3h = mul_up(a2h, aih)
        for j in 0:(nb3-1)
            bjh = cld(big(j+1)*B, big(nb3))
            diff = mul_dn(W_l, W_l) - mul_up(bjh, bjh) - a2h
            diff <= 0 && continue
            cm = fdiv_dn(mul_dn(W_l, mul_dn(mul_dn(diff, diff), diff)), 6*mul_up(a3h, mul_up(W_h, W_h) - mul_dn(bjh, bjh)))
            t3 += mul_dn(cm, exp_neg_lo(V_rect_hi(ail, aih, bjh, W_h, W3_3)))
        end
    end
    t3 = 2 * mul_dn(mul_dn(t3, da3), db3)
    plo = t0 + t1 + t2 + t3
    c0 = frac_lo(big(999)//1000) - frac_up(big(55*122)//100000)
    c1 = frac_up(big(55*16)//100)
    Rlo = mul_dn(mul_dn(plo, plo), c0 - mul_up(c1, plo))
    sav = fdiv_dn(2*Rlo, 3*W_h)
    return gs - sav, plo, sav
end

function verify_cert(cert::Dict{String,Any}; verbose::Bool=true)
    get(cert, "schema_version", "") == "c12a_ub_cert_v1" || fail("Bad schema_version")
    p = cert["parameters"]
    W_q = parse_rat(p["W_du2026"]); gs_q = parse_rat(p["g_star_du2026"])
    W_q == 49//20 || fail("W != 49/20")
    gs_q >= 2085559//2500000 || fail("g_star below [Du2026-12a]")
    amin_q = parse_rat(p["a_min"]); amax_q = parse_rat(p["a_max"])
    B_q = parse_rat(p["B"]); Rc_q = parse_rat(p["R_cap"]); r_q = parse_rat(p["r_slice"])
    L_cool = Int(p["L_cool"])

    (0 < amin_q < r_q < amax_q <= Rc_q) || fail("Bad ordering")
    (0 < B_q < W_q && r_q^2 + B_q^2 <= W_q^2) || fail("Bad B")
    Rc_q > W_q + B_q || fail("R_cap <= W+B")
    L_gap_q = big(L_cool)//1 - 1 - 2*Rc_q
    L_gap_q > 1 || fail("L_gap <= 1")
    amin_q^2 + W_q^2 <= 2*amin_q*Rc_q || fail("a_min outside disk")
    amax_q^2 + (W_q + B_q)^2 <= 2*amax_q*Rc_q || fail("a_max below flat top")

    W_l = frac_lo(W_q); W_h = frac_up(W_q); W3_3 = frac_up(W_q^3 // 3); gs_h = frac_up(gs_q)
    al = frac_lo(amin_q); al_u = frac_up(amin_q); ah = frac_up(amax_q); ah_d = frac_lo(amax_q)
    B_l = frac_lo(B_q); B_h = frac_up(B_q); Rc_l = frac_lo(Rc_q); Rc_h = frac_up(Rc_q)
    r_l = frac_lo(r_q); r_h = frac_up(r_q); Lg_l = frac_lo(L_gap_q); Lg_h = frac_up(L_gap_q)

    g = cert["grid"]
    nb1 = Int(g["N_b_t1"]); na2 = Int(g["N_a_t2"]); nb2 = Int(g["N_b_t2"])
    na3 = Int(g["N_a_t3"]); nb3 = Int(g["N_b_t3"]); nz = Int(g["N_z_K0"])
    nbpt = Int(g["N_b_pt"]); nts = Int(g["N_t_short"]); ntl1 = Int(g["N_t_long_short"]); ntl2 = Int(g["N_t_long_tail"])

    t0 = exp_neg_lo(V_rect_hi(r_l, r_h, ZERO_B, W_h, W3_3))
    bm_r = b_max_lo(r_l, B_l, Rc_l, W_h); db1 = fld(bm_r, big(nb1)); t1s = ZERO_B
    for k in 0:(nb1-1)
        br = big(k+1)*db1; wb = W_l - br
        t1s += mul_dn(fdiv_dn(mul_dn(wb, wb), r_h), exp_neg_lo(V_rect_hi(r_l, r_h, br, W_h, W3_3)))
    end
    t1 = mul_dn(t1s, db1)

    da2 = fld(r_l - al_u, big(na2)); t2s = ZERO_B; w2l = mul_dn(W_l, W_l); w2h = mul_up(W_h, W_h)
    for i in 0:(na2-1)
        ail = al_u + big(i)*da2; aih = ail + da2
        bml = b_max_lo(ail, B_l, Rc_l, W_h); bml <= 0 && continue
        db2 = fld(bml, big(nb2)); db2 <= 0 && continue
        a3Wh = mul_up(mul_up(mul_up(ail, ail), ail), W_h); ta = fld(mul_dn(ail, W_l), 2); rs = ZERO_B
        for j in 0:(nb2-1)
            bjh = big(j+1)*db2
            cp = ta - fdiv_up(a3Wh, 6*(w2l - mul_up(bjh, bjh)))
            rs += mul_dn(fld(ONE, 2) + cp, exp_neg_lo(V_rect_hi(ail, aih, bjh, W_h, W3_3)))
        end
        t2s += mul_dn(rs, db2)
    end
    t2 = 2 * mul_dn(t2s, da2)

    da3 = fld(ah_d - r_h, big(na3)); t3s = ZERO_B
    for i in 0:(na3-1)
        ail = r_h + big(i)*da3; aih = ail + da3
        bml = b_max_lo(ail, B_l, Rc_l, W_h); bml <= 0 && continue
        db3 = fld(bml, big(nb3)); db3 <= 0 && continue
        a2h = mul_up(aih, aih); a3h = mul_up(a2h, aih); rs = ZERO_B
        for j in 0:(nb3-1)
            bjh = big(j+1)*db3
            diff = w2l - mul_up(bjh, bjh) - a2h
            diff <= 0 && continue
            cm = fdiv_dn(mul_dn(W_l, mul_dn(mul_dn(diff, diff), diff)), 6*mul_up(a3h, w2h - mul_dn(bjh, bjh)))
            rs += mul_dn(cm, exp_neg_lo(V_rect_hi(ail, aih, bjh, W_h, W3_3)))
        end
        t3s += mul_dn(rs, db3)
    end
    t3 = 2 * mul_dn(t3s, da3)
    p_lo = t0 + t1 + t2 + t3

    dz_h = div_up(W_h, big(nz)); k0s = ZERO_B
    for k in 0:(nz-1)
        zl = fld(big(k)*W_l, big(nz))
        m1 = fdiv_dn(mul_dn(zl + W_l, zl + W_l), 4*Rc_h)
        m2 = h_min_lo(zl > B_h ? zl - B_h : ZERO_B, al, ah_d)
        k0s += exp_neg_hi(2 * mul_dn(W_l, max(m1, m2)))
    end
    K0_h = 2 * mul_up(k0s, dz_h)

    mu_l = mul_dn(Lg_l, W_l)
    poly = ONE; term = ONE
    for i in 1:4
        term = div_up(mul_up(term, mu_l), big(i))
        poly += term
    end
    fp_h = 3 * mul_up(exp_neg_hi(mu_l), poly)
    p_Gj_l = fp_h < ONE ? ONE - fp_h : ZERO_B

    p_ub = eval_p_t_ub(Rc_l, B_h, al, ah, Rc_l, Rc_h, W_l, W_h, nbpt)
    t_st = fld(al, 2)
    t_sh = min(Rc_h, Lg_h - t_st)
    dts = div_up(t_sh - t_st, big(nts)); sps = ZERO_B
    for k in 0:(nts-1)
        tl = t_st + fld(big(k)*(t_sh - t_st), big(nts))
        sps += eval_p_t_ub(tl, B_h, al, ah, Rc_l, Rc_h, W_l, W_h, nbpt)
    end
    int_ps = mul_up(sps, dts)
    spc = (Lg_h - t_st) > Rc_l ? (Lg_h - t_st - Rc_l) : ZERO_B

    @inline function K_long(tr::BigInt)::BigInt
        tr >= Lg_l && return K0_h
        return min(K0_h, 2 * mul_up(W_h, exp_neg_hi(2 * mul_dn(W_l, Lg_l - tr))))
    end
    dtl1 = div_up(Rc_h - t_st, big(ntl1)); sl1 = ZERO_B
    for k in 0:(ntl1-1)
        tl = t_st + fld(big(k)*(Rc_h - t_st), big(ntl1))
        tr = t_st + cld(big(k+1)*(Rc_h - t_st), big(ntl1))
        sl1 += mul_up(K_long(tr), eval_p_t_ub(tl, B_h, al, ah, Rc_l, Rc_h, W_l, W_h, nbpt))
    end
    int_l1 = mul_up(sl1, dtl1)

    t_te = big(L_cool)*ONE - t_st
    dtl2 = div_up(t_te - Rc_l, big(ntl2)); sl2 = ZERO_B
    for k in 0:(ntl2-1)
        tr = Rc_l + cld(big(k+1)*(t_te - Rc_l), big(ntl2))
        sl2 += K_long(tr)
    end
    lpc = mul_up(sl2, dtl2)

    c0_l = p_Gj_l - mul_up(K0_h, int_ps) - 2*int_l1
    c1_h = mul_up(K0_h, spc) + 2*lpc
    (c0_l > 0 && p_lo < p_ub && 3*mul_up(c1_h, p_ub) < 2*c0_l) || fail("Monotonicity failed")
    R_l = mul_dn(mul_dn(p_lo, p_lo), c0_l - mul_up(c1_h, p_lo))
    sav_l = fdiv_dn(2*R_l, 3*W_h)
    beta_ub = gs_h - sav_l

    cl = cert["claimed_bounds"]
    p_lo >= frac_up(parse_rat(cl["p_lo"])) || fail("p_lo failed")
    p_ub <= frac_lo(parse_rat(cl["p_ub"])) || fail("p_ub failed")
    K0_h <= frac_lo(parse_rat(cl["K0_hi"])) || fail("K0_hi failed")
    sav_l >= frac_up(parse_rat(cl["saving_lo"])) || fail("saving_lo failed")
    beta_ub <= frac_lo(parse_rat(cl["beta_ub"])) || fail("beta_ub failed")
    beta_ub < frac_lo(parse_rat(cl["headline_ub"])) || fail("headline_ub failed")
    frac_lo(parse_rat(cl["headline_ub"])) < frac_lo(parse_rat(cl["prior_teorth_wr_gu2026"])) || fail("no beat")

    if verbose
        println("  p_lo certified       = ", fmt_dec(p_lo, 12))
        println("  p_ub certified       = ", fmt_dec(p_ub, 12))
        println("  K0_hi certified      = ", fmt_dec(K0_h, 12), ", P(G_j)_lo = ", fmt_dec(p_Gj_l, 12))
        println("  Saving per unit area = ", fmt_dec(sav_l, 12))
        println("  TOTAL beta_2 UB      = ", fmt_dec(beta_ub, 12), " < ", cl["headline_ub"])
    end
    return (p_lo=p_lo, p_ub=p_ub, K0_h=K0_h, sav_l=sav_l, beta_ub=beta_ub)
end

function run_negative_controls(cert)
    function expect_fail(name, f)
        ok = false
        try; f(); catch; ok = true; end
        ok || fail("Negative control $name NOT rejected!")
    end
    expect_fail("j1_json_float", () -> parse_json_no_floats("{\"x\": 0.5}"))
    c2 = deepcopy(cert); c2["parameters"]["g_star_du2026"] = "8342235/10000000"
    expect_fail("j2_deflated_g_star", () -> verify_cert(c2; verbose=false))
    c3 = deepcopy(cert); c3["parameters"]["L_cool"] = 12
    expect_fail("j3_bad_L_cool", () -> verify_cert(c3; verbose=false))
    c4 = deepcopy(cert); c4["parameters"]["B"] = "21/10"
    expect_fail("j4_bad_B", () -> verify_cert(c4; verbose=false))
    c5 = deepcopy(cert); c5["claimed_bounds"]["beta_ub"] = "834210/1000000"
    expect_fail("j5_overclaim_ub", () -> verify_cert(c5; verbose=false))
    c6 = deepcopy(cert); c6["claimed_bounds"]["headline_ub"] = c6["claimed_bounds"]["prior_teorth_wr_gu2026"]
    expect_fail("j6_non_strict_beat", () -> verify_cert(c6; verbose=false))
    return 6
end

function main()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c12a_ub_cert.json")
    println("=== Independent Julia Engine 2 Verifier (Decimal 10^36) for C_12a UB (WR #49) ===")
    cert = parse_json_no_floats(read(cert_path, String))
    println("[1/4] Strict zero-float JSON parse PASS.")
    gu_ub, gu_p, gu_s = run_gu_calibration()
    gu_ub < frac_lo(big(83422)//100000) || fail("Gu calibration failed")
    println("[2/4] Calibration PASS: [Gu2026] reproduced at ", fmt_dec(gu_ub, 12), " < 0.83422.")
    println("[3/4] Verifying C_12a UB certificate:")
    res = verify_cert(cert; verbose=true)
    res.beta_ub < gu_ub || fail("Did not strictly beat Gu calibration")
    nneg = run_negative_controls(cert)
    println("[4/4] Negative controls PASS: $nneg/$nneg rejected.")
    println("ALL JULIA ENGINE 2 CHECKS PASSED.")
end

main()
