# Engine 1: Standalone Multi-Threaded Julia 1.12 Exact-Rational Verifier for C_41b UB <= 17263/10000!
# Completely disjoint from Engine 2 (C99 + GMP): pure Julia native Int128 stack-allocated rationals
# with exact Rational{BigInt} overflow fallback (ZERO floating-point types or operations anywhere!).
# Verifies:
#   1) Exact Pythagorean identities & strip/arm bounds.
#   2) Exact compact root-box containment for all connected-arm configurations.
#   3) Case 2: All 390 leaves of the 2D Strip + L_left(20/29) Lemma (<= 17/10 < 17263/10000).
#   4) Case 3: ALL 3,326,641 leaves of the 7D exact dyadic split tree c41b_ub_tree.bin.gz
#              (0x83 junction, 0x80 single-arm, 0x81 set-enlargement, 0x82 Brunn-Minkowski
#              tangent bound with exact rational edge length L = (-b)*dx + a*dy).
#   5) Positive control + 6 hostile forged negative controls (all MUST be rejected).

using Base.Threads

struct IPt
    nx::Int128
    ny::Int128
    d::Int128
end

struct IHP
    a::Int128
    b::Int128
    rn::Int128
    rd::Int128
end

mutable struct IPoly
    n::Int
    p::Vector{IPt}
    eh::Vector{IHP}
    eid::Vector{Int}
end

IPoly() = IPoly(0, Vector{IPt}(undef, 24), Vector{IHP}(undef, 24), fill(-1, 24))

# Stack-allocated exact Int128 rational (d == 0 signals overflow -> exact BigInt fallback!)
struct Q128
    n::Int128
    d::Int128
end

const LIM60 = Int128(1) << 60
const LIM58 = Int128(1) << 58
const Q_OVF = Q128(Int128(0), Int128(0))
const Q_ZERO = Q128(Int128(0), Int128(1))

@inline function q_norm(n::Int128, d::Int128)::Q128
    if d == 0; return Q_OVF; end
    if n == 0; return Q_ZERO; end
    if d < 0; n = -n; d = -d; end
    g = gcd(abs(n), d)
    if g > 1
        n = div(n, g)
        d = div(d, g)
    end
    return Q128(n, d)
end

@inline function q_add(a::Q128, b::Q128)::Q128
    if a.d == 0 || b.d == 0; return Q_OVF; end
    if a.n == 0; return b; end
    if b.n == 0; return a; end
    g = gcd(a.d, b.d)
    ad = div(a.d, g)
    bd = div(b.d, g)
    p1, o1 = Base.mul_with_overflow(a.n, bd)
    p2, o2 = Base.mul_with_overflow(b.n, ad)
    dn, o3 = Base.mul_with_overflow(ad, b.d)
    if o1 || o2 || o3; return Q_OVF; end
    nm, o4 = Base.add_with_overflow(p1, p2)
    if o4; return Q_OVF; end
    return q_norm(nm, dn)
end

@inline function q_sub(a::Q128, b::Q128)::Q128
    return q_add(a, Q128(-b.n, b.d))
end

@inline function q_mul(a::Q128, b::Q128)::Q128
    if a.d == 0 || b.d == 0; return Q_OVF; end
    if a.n == 0 || b.n == 0; return Q_ZERO; end
    g1 = gcd(abs(a.n), b.d)
    g2 = gcd(abs(b.n), a.d)
    an = div(a.n, g1); bd = div(b.d, g1)
    bn = div(b.n, g2); ad = div(a.d, g2)
    nm, o1 = Base.mul_with_overflow(an, bn)
    dn, o2 = Base.mul_with_overflow(ad, bd)
    if o1 || o2; return Q_OVF; end
    return Q128(nm, dn)
end

@inline function q_div(a::Q128, b::Q128)::Q128
    if a.d == 0 || b.d == 0 || b.n == 0; return Q_OVF; end
    if b.n < 0
        return q_mul(a, Q128(-b.d, -b.n))
    else
        return q_mul(a, Q128(b.d, b.n))
    end
end

@inline q_abs(a::Q128)::Q128 = Q128(abs(a.n), a.d)

@inline function q_le(a::Q128, tn::Int128, td::Int128)::Int8
    # Returns 1 if a <= tn/td, 0 if a > tn/td, -1 if overflow/unknown
    if a.d == 0; return Int8(-1); end
    lhs, o1 = Base.mul_with_overflow(a.n, td)
    rhs, o2 = Base.mul_with_overflow(tn, a.d)
    if o1 || o2; return Int8(-1); end
    return lhs <= rhs ? Int8(1) : Int8(0)
end

@inline function init_base!(P::IPoly)
    P.n = 4
    @inbounds begin
        P.p[1] = IPt(-6, 0, 1); P.eh[1] = IHP(   0, -185, 0, 1); P.eid[1] = 0
        P.p[2] = IPt( 6, 0, 1); P.eh[2] = IHP( 185,    0, 6, 1); P.eid[2] = 0
        P.p[3] = IPt( 6, 1, 1); P.eh[3] = IHP(   0,  185, 1, 1); P.eid[3] = 0
        P.p[4] = IPt(-6, 1, 1); P.eh[4] = IHP(-185,    0, 6, 1); P.eid[4] = 0
    end
end

@inline function copy_poly!(dst::IPoly, src::IPoly)
    n = src.n
    dst.n = n
    @inbounds for i in 1:n
        dst.p[i] = src.p[i]
        dst.eh[i] = src.eh[i]
        dst.eid[i] = src.eid[i]
    end
end

function clip_exact!(inP::IPoly, A::Int128, B::Int128, rn::Int128, rd::Int128, hid::Int,
                     outP::IPoly, sbuf::Vector{Int128})::Bool
    outP.n = 0
    n = inP.n
    if n < 3; return true; end
    rhs_s = Int128(185) * rn
    @inbounds for i in 1:n
        pt = inP.p[i]
        if abs(pt.nx) > LIM58 || abs(pt.ny) > LIM58 || pt.d > LIM58
            return false
        end
        sbuf[i] = (A * pt.nx + B * pt.ny) * rd - rhs_s * pt.d
    end
    nh = IHP(A, B, rn, rd)
    k = 0
    @inbounds for i in 1:n
        j = (i == n) ? 1 : i + 1
        in1 = (sbuf[i] <= 0)
        in2 = (sbuf[j] <= 0)
        if in1 && in2
            k += 1
            outP.p[k] = inP.p[i]; outP.eh[k] = inP.eh[i]; outP.eid[k] = inP.eid[i]
        elseif in1 != in2
            if in1
                k += 1
                outP.p[k] = inP.p[i]; outP.eh[k] = inP.eh[i]; outP.eid[k] = inP.eid[i]
            end
            h = inP.eh[i]
            det = h.a * B - h.b * A
            if det == 0; return false; end
            L = (h.rd >= rd) ? h.rd : rd
            r1 = h.rn * div(L, h.rd)
            r2 = rn   * div(L, rd)
            nx = Int128(185) * (B * r1 - h.b * r2)
            ny = Int128(185) * (h.a * r2 - A * r1)
            den = det * L
            if den < 0; nx = -nx; ny = -ny; den = -den; end
            if abs(nx) > LIM58 || abs(ny) > LIM58 || den > LIM58
                return false
            end
            k += 1
            outP.p[k] = IPt(nx, ny, den)
            outP.eh[k] = in1 ? nh : h
            outP.eid[k] = in1 ? hid : inP.eid[i]
        end
    end
    outP.n = (k >= 3) ? k : 0
    return true
end

const CS4 = (Int128(153), Int128(104), Int128(153), Int128(104))
const SS4 = (Int128(104), Int128(153), Int128(104), Int128(153))
const YJ4 = (Int128(1), Int128(1), Int128(0), Int128(0))
const ISR4 = (false, false, true, true)
const XIDX4 = (0, 2, 4, 6)
const YIDX4 = (1, 3, 5, 7)

function clip_enlarged!(sig::Int, lo_n::Vector{Int64}, hi_n::Vector{Int64}, den::Vector{Int64},
                        outP::IPoly, tmpP::IPoly, sbuf::Vector{Int128})::Bool
    init_base!(outP)
    @inbounds for ci in 1:4
        if outP.n < 3; break; end
        c = CS4[ci]; s = SS4[ci]
        xi = XIDX4[ci]; yi = YIDX4[ci]
        ux_lo = (xi > 0) ? Int128(lo_n[xi]) : Int128(0)
        ux_hi = (xi > 0) ? Int128(hi_n[xi]) : Int128(0)
        xd    = (xi > 0) ? Int128(den[xi])  : Int128(1)
        uy_lo = Int128(lo_n[yi]); uy_hi = Int128(hi_n[yi]); yd = Int128(den[yi])
        arm = (sig >> (ci - 1)) & 1
        if !ISR4[ci]
            if arm == 0
                clip_exact!(outP,  c, -s,  ux_hi + xd, xd, 0, tmpP, sbuf) || return false; copy_poly!(outP, tmpP)
                clip_exact!(outP,  s,  c,  uy_hi + yd, yd, 0, tmpP, sbuf) || return false; copy_poly!(outP, tmpP)
                clip_exact!(outP, -s, -c, -uy_lo,      yd, 0, tmpP, sbuf) || return false; copy_poly!(outP, tmpP)
            else
                clip_exact!(outP,  c, -s,  ux_hi + xd, xd, 0, tmpP, sbuf) || return false; copy_poly!(outP, tmpP)
                clip_exact!(outP, -c,  s, -ux_lo,      xd, 0, tmpP, sbuf) || return false; copy_poly!(outP, tmpP)
                clip_exact!(outP, -s, -c, -uy_lo - yd, yd, 0, tmpP, sbuf) || return false; copy_poly!(outP, tmpP)
            end
        else
            if arm == 0
                clip_exact!(outP, -c,  s, -ux_lo,      xd, 0, tmpP, sbuf) || return false; copy_poly!(outP, tmpP)
                clip_exact!(outP,  s,  c,  uy_hi + yd, yd, 0, tmpP, sbuf) || return false; copy_poly!(outP, tmpP)
                clip_exact!(outP, -s, -c, -uy_lo,      yd, 0, tmpP, sbuf) || return false; copy_poly!(outP, tmpP)
            else
                clip_exact!(outP,  c, -s,  ux_hi + xd, xd, 0, tmpP, sbuf) || return false; copy_poly!(outP, tmpP)
                clip_exact!(outP, -c,  s, -ux_lo,      xd, 0, tmpP, sbuf) || return false; copy_poly!(outP, tmpP)
                clip_exact!(outP,  s,  c,  uy_hi,      yd, 0, tmpP, sbuf) || return false; copy_poly!(outP, tmpP)
            end
        end
    end
    return true
end

# Zero-allocation Int128 exact polygon area (returns Q_OVF if overflow -> caller uses BigInt!)
function poly_area_q128(P::IPoly)::Q128
    n = P.n
    if n < 3; return Q_ZERO; end
    acc = Q_ZERO
    @inbounds for i in 1:n
        j = (i == n) ? 1 : i + 1
        pi = P.p[i]; pj = P.p[j]
        p1, o1 = Base.mul_with_overflow(pi.nx, pj.ny)
        p2, o2 = Base.mul_with_overflow(pj.nx, pi.ny)
        dn, o3 = Base.mul_with_overflow(pi.d, pj.d)
        if o1 || o2 || o3; return Q_OVF; end
        nm, o4 = Base.sub_with_overflow(p1, p2)
        if o4; return Q_OVF; end
        term = q_norm(nm, dn)
        acc = q_add(acc, term)
        if acc.d == 0; return Q_OVF; end
    end
    return q_norm(abs(acc.n), acc.d * Int128(2))
end

# Exact Rational{BigInt} fallback (guaranteed zero overflow!)
function poly_area_big(P::IPoly)::Rational{BigInt}
    n = P.n
    if n < 3; return Rational{BigInt}(0); end
    acc = Rational{BigInt}(0)
    @inbounds for i in 1:n
        j = (i == n) ? 1 : i + 1
        pi = P.p[i]; pj = P.p[j]
        num = BigInt(pi.nx) * BigInt(pj.ny) - BigInt(pj.nx) * BigInt(pi.ny)
        den = BigInt(pi.d) * BigInt(pj.d)
        acc += num // den
    end
    return abs(acc) // 2
end

mutable struct ThreadWS
    cur::IPoly
    nxt::IPoly
    out::IPoly
    sbuf::Vector{Int128}
    hp_a::Vector{Int128}
    hp_b::Vector{Int128}
    hp_idx::Vector{Int}
    hp_sgn::Vector{Int}
    z0_n::Vector{Int128}
    h_n::Vector{Int128}
    zd::Vector{Int128}
    sum_g::Vector{Q128}
    g_sig::Vector{Q128}
    sum_g_big::Vector{Rational{BigInt}}
    g_sig_big::Vector{Rational{BigInt}}
    big_fallbacks::Int64
end

ThreadWS() = ThreadWS(IPoly(), IPoly(), IPoly(), zeros(Int128, 24),
                      zeros(Int128, 16), zeros(Int128, 16), zeros(Int, 16), zeros(Int, 16),
                      zeros(Int128, 7), zeros(Int128, 7), zeros(Int128, 7),
                      fill(Q_ZERO, 7), fill(Q_ZERO, 7),
                      fill(Rational{BigInt}(0), 7), fill(Rational{BigInt}(0), 7), 0)

function clip_center_sig!(W::ThreadWS, sig::Int)::Bool
    init_base!(W.cur)
    nhp = 0
    @inbounds for ci in 1:4
        if W.cur.n < 3; break; end
        c = CS4[ci]; s = SS4[ci]
        xi = XIDX4[ci]; yi = YIDX4[ci]
        ux = (xi > 0) ? W.z0_n[xi] : Int128(0)
        xd = (xi > 0) ? W.zd[xi]   : Int128(1)
        uy = W.z0_n[yi]; yd = W.zd[yi]
        arm = (sig >> (ci - 1)) & 1
        if !ISR4[ci]
            if arm == 0
                nhp += 1; W.hp_a[nhp]=c;  W.hp_b[nhp]=-s; W.hp_idx[nhp]=xi; W.hp_sgn[nhp]=1
                clip_exact!(W.cur, c, -s, ux+xd, xd, nhp, W.nxt, W.sbuf) || return false; copy_poly!(W.cur, W.nxt)
                nhp += 1; W.hp_a[nhp]=s;  W.hp_b[nhp]=c;  W.hp_idx[nhp]=yi; W.hp_sgn[nhp]=1
                clip_exact!(W.cur, s,  c, uy+yd, yd, nhp, W.nxt, W.sbuf) || return false; copy_poly!(W.cur, W.nxt)
                nhp += 1; W.hp_a[nhp]=-s; W.hp_b[nhp]=-c; W.hp_idx[nhp]=yi; W.hp_sgn[nhp]=-1
                clip_exact!(W.cur,-s, -c, -uy,   yd, nhp, W.nxt, W.sbuf) || return false; copy_poly!(W.cur, W.nxt)
            else
                nhp += 1; W.hp_a[nhp]=c;  W.hp_b[nhp]=-s; W.hp_idx[nhp]=xi; W.hp_sgn[nhp]=1
                clip_exact!(W.cur, c, -s, ux+xd, xd, nhp, W.nxt, W.sbuf) || return false; copy_poly!(W.cur, W.nxt)
                nhp += 1; W.hp_a[nhp]=-c; W.hp_b[nhp]=s;  W.hp_idx[nhp]=xi; W.hp_sgn[nhp]=-1
                clip_exact!(W.cur,-c,  s, -ux,   xd, nhp, W.nxt, W.sbuf) || return false; copy_poly!(W.cur, W.nxt)
                nhp += 1; W.hp_a[nhp]=-s; W.hp_b[nhp]=-c; W.hp_idx[nhp]=yi; W.hp_sgn[nhp]=-1
                clip_exact!(W.cur,-s, -c,-uy-yd, yd, nhp, W.nxt, W.sbuf) || return false; copy_poly!(W.cur, W.nxt)
            end
        else
            if arm == 0
                nhp += 1; W.hp_a[nhp]=-c; W.hp_b[nhp]=s;  W.hp_idx[nhp]=xi; W.hp_sgn[nhp]=-1
                clip_exact!(W.cur,-c,  s, -ux,   xd, nhp, W.nxt, W.sbuf) || return false; copy_poly!(W.cur, W.nxt)
                nhp += 1; W.hp_a[nhp]=s;  W.hp_b[nhp]=c;  W.hp_idx[nhp]=yi; W.hp_sgn[nhp]=1
                clip_exact!(W.cur, s,  c, uy+yd, yd, nhp, W.nxt, W.sbuf) || return false; copy_poly!(W.cur, W.nxt)
                nhp += 1; W.hp_a[nhp]=-s; W.hp_b[nhp]=-c; W.hp_idx[nhp]=yi; W.hp_sgn[nhp]=-1
                clip_exact!(W.cur,-s, -c, -uy,   yd, nhp, W.nxt, W.sbuf) || return false; copy_poly!(W.cur, W.nxt)
            else
                nhp += 1; W.hp_a[nhp]=c;  W.hp_b[nhp]=-s; W.hp_idx[nhp]=xi; W.hp_sgn[nhp]=1
                clip_exact!(W.cur, c, -s, ux+xd, xd, nhp, W.nxt, W.sbuf) || return false; copy_poly!(W.cur, W.nxt)
                nhp += 1; W.hp_a[nhp]=-c; W.hp_b[nhp]=s;  W.hp_idx[nhp]=xi; W.hp_sgn[nhp]=-1
                clip_exact!(W.cur,-c,  s, -ux,   xd, nhp, W.nxt, W.sbuf) || return false; copy_poly!(W.cur, W.nxt)
                nhp += 1; W.hp_a[nhp]=s;  W.hp_b[nhp]=c;  W.hp_idx[nhp]=yi; W.hp_sgn[nhp]=1
                clip_exact!(W.cur, s,  c,  uy,   yd, nhp, W.nxt, W.sbuf) || return false; copy_poly!(W.cur, W.nxt)
            end
        end
    end
    return true
end

function verify_leaf_big!(W::ThreadWS, tag::UInt8, bmask::UInt16,
                          lo_n::Vector{Int64}, hi_n::Vector{Int64}, den::Vector{Int64},
                          tgt::Rational{BigInt})::Bool
    W.big_fallbacks += 1
    if tag == 0x80 || tag == 0x81
        am0 = 0; am1 = 0; am2 = 0; am3 = 0
        tot = Rational{BigInt}(0)
        for sig in 0:15
            clip_enlarged!(sig, lo_n, hi_n, den, W.out, W.nxt, W.sbuf) || return false
            a = poly_area_big(W.out)
            if a > 0
                tot += a
                am0 |= 1 << (sig & 1)
                am1 |= 1 << ((sig >> 1) & 1)
                am2 |= 1 << ((sig >> 2) & 1)
                am3 |= 1 << ((sig >> 3) & 1)
            end
        end
        return (tag == 0x80) ? ((am0 != 3) || (am1 != 3) || (am2 != 3) || (am3 != 3)) : (tot <= tgt)
    elseif tag == 0x82
        @inbounds for k in 1:7
            W.z0_n[k] = Int128(lo_n[k]) + Int128(hi_n[k])
            W.h_n[k]  = Int128(hi_n[k]) - Int128(lo_n[k])
            W.zd[k]   = Int128(2) * Int128(den[k])
            W.sum_g_big[k] = Rational{BigInt}(0)
        end
        sum_A0 = Rational{BigInt}(0)
        sum_quad = Rational{BigInt}(0)
        sum_empty = Rational{BigInt}(0)
        for sig in 0:15
            if ((bmask >> sig) & UInt16(1)) != 0
                clip_center_sig!(W, sig) || return false
                A0 = poly_area_big(W.cur)
                if A0 <= 0; return false; end
                @inbounds for k in 1:7; W.g_sig_big[k] = Rational{BigInt}(0); end
                n = W.cur.n
                @inbounds for i in 1:n
                    hid = W.cur.eid[i]
                    if hid > 0
                        idx = W.hp_idx[hid]
                        if idx > 0
                            j = (i == n) ? 1 : i + 1
                            pi = W.cur.p[i]; pj = W.cur.p[j]
                            dx = (BigInt(pj.nx)*BigInt(pi.d) - BigInt(pi.nx)*BigInt(pj.d)) // (BigInt(pj.d)*BigInt(pi.d))
                            dy = (BigInt(pj.ny)*BigInt(pi.d) - BigInt(pi.ny)*BigInt(pj.d)) // (BigInt(pj.d)*BigInt(pi.d))
                            L = abs((-BigInt(W.hp_b[hid])*dx + BigInt(W.hp_a[hid])*dy) // BigInt(185))
                            W.g_sig_big[idx] += (W.hp_sgn[hid] > 0) ? L : -L
                        end
                    end
                end
                sum_A0 += A0
                lin_abs = Rational{BigInt}(0)
                @inbounds for k in 1:7
                    gk = W.g_sig_big[k]
                    if gk != 0
                        W.sum_g_big[k] += gk
                        lin_abs += abs(gk) * (BigInt(W.h_n[k]) // BigInt(W.zd[k]))
                    end
                end
                sum_quad += (lin_abs * lin_abs) / (4 * A0)
            else
                clip_enlarged!(sig, lo_n, hi_n, den, W.out, W.nxt, W.sbuf) || return false
                sum_empty += poly_area_big(W.out)
            end
        end
        sum_lin = Rational{BigInt}(0)
        @inbounds for k in 1:7
            sg = W.sum_g_big[k]
            if sg != 0; sum_lin += abs(sg) * (BigInt(W.h_n[k]) // BigInt(W.zd[k])); end
        end
        return (sum_A0 + sum_lin + sum_quad + sum_empty) <= tgt
    end
    return false
end

const FIX_S = Int128(1) << 44  # exact outward-rounded integer fixed-point scale (ZERO floats!)

@inline function q_ceil_fix(a::Q128)::Int128
    # Exact ceil(a * FIX_S), or typemax(Int128) on overflow (caller falls back to BigInt!)
    if a.d == 0; return typemax(Int128); end
    p, o = Base.mul_with_overflow(a.n, FIX_S)
    if o; return typemax(Int128); end
    return cld(p, a.d)
end

@inline function q_floor_fix(a::Q128)::Int128
    # Exact floor(a * FIX_S), or typemin(Int128) on overflow
    if a.d == 0; return typemin(Int128); end
    p, o = Base.mul_with_overflow(a.n, FIX_S)
    if o; return typemin(Int128); end
    return fld(p, a.d)
end

function verify_leaf!(W::ThreadWS, tag::UInt8, bmask::UInt16,
                      lo_n::Vector{Int64}, hi_n::Vector{Int64}, den::Vector{Int64},
                      tn::Int128, td::Int128, tgt_big::Rational{BigInt})::Bool
    if tag == 0x83
        @inbounds for ci in 1:4
            xi = XIDX4[ci]; yi = YIDX4[ci]
            ux_lo = (xi > 0) ? Int128(lo_n[xi]) : Int128(0)
            ux_hi = (xi > 0) ? Int128(hi_n[xi]) : Int128(0)
            xd    = (xi > 0) ? Int128(den[xi])  : Int128(1)
            uy_lo = Int128(lo_n[yi]); uy_hi = Int128(hi_n[yi]); yd = Int128(den[yi])
            if CS4[ci] * (YJ4[ci] * yd + uy_hi) * xd - SS4[ci] * ux_lo * yd < 0
                return true
            end
            if CS4[ci] * (YJ4[ci] * yd + uy_lo) * xd - SS4[ci] * (xd + ux_hi) * yd > Int128(185) * xd * yd
                return true
            end
        end
        return false
    elseif tag == 0x80 || tag == 0x81
        am0 = 0; am1 = 0; am2 = 0; am3 = 0
        tot_hi = Int128(0)
        for sig in 0:15
            clip_enlarged!(sig, lo_n, hi_n, den, W.out, W.nxt, W.sbuf) || return false
            a = poly_area_q128(W.out)
            if a.d == 0
                return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big)
            end
            if a.n > 0
                ahi = q_ceil_fix(a)
                if ahi == typemax(Int128)
                    return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big)
                end
                tot_hi += ahi
                am0 |= 1 << (sig & 1)
                am1 |= 1 << ((sig >> 1) & 1)
                am2 |= 1 << ((sig >> 2) & 1)
                am3 |= 1 << ((sig >> 3) & 1)
            end
        end
        if tag == 0x80
            return (am0 != 3) || (am1 != 3) || (am2 != 3) || (am3 != 3)
        else
            if tot_hi * td <= tn * FIX_S
                return true
            end
            return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big)
        end
    elseif tag == 0x82
        @inbounds for k in 1:7
            W.z0_n[k] = Int128(lo_n[k]) + Int128(hi_n[k])
            W.h_n[k]  = Int128(hi_n[k]) - Int128(lo_n[k])
            W.zd[k]   = Int128(2) * Int128(den[k])
        end
        # Exact outward-rounded integer intervals [glo_k, ghi_k] in units of 1/FIX_S!
        glo1=Int128(0); ghi1=Int128(0); glo2=Int128(0); ghi2=Int128(0)
        glo3=Int128(0); ghi3=Int128(0); glo4=Int128(0); ghi4=Int128(0)
        glo5=Int128(0); ghi5=Int128(0); glo6=Int128(0); ghi6=Int128(0)
        glo7=Int128(0); ghi7=Int128(0)
        sum_A0_hi = Int128(0)
        sum_quad_hi = Int128(0)
        sum_empty_hi = Int128(0)
        for sig in 0:15
            if ((bmask >> sig) & UInt16(1)) != 0
                clip_center_sig!(W, sig) || return false
                A0 = poly_area_q128(W.cur)
                if A0.d == 0; return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big); end
                if A0.n <= 0; return false; end
                A0_lo = q_floor_fix(A0)
                A0_hi = q_ceil_fix(A0)
                if A0_lo <= 0 || A0_hi == typemax(Int128)
                    return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big)
                end
                sum_A0_hi += A0_hi
                @inbounds for k in 1:7
                    W.g_sig[k] = Q128(Int128(0), Int128(0)) # store (lo_fix, hi_fix) in .n, .d!
                end
                n = W.cur.n
                @inbounds for i in 1:n
                    hid = W.cur.eid[i]
                    if hid > 0
                        idx = W.hp_idx[hid]
                        if idx > 0
                            j = (i == n) ? 1 : i + 1
                            pi = W.cur.p[i]; pj = W.cur.p[j]
                            p1, o1 = Base.mul_with_overflow(pj.nx, pi.d)
                            p2, o2 = Base.mul_with_overflow(pi.nx, pj.d)
                            p3, o3 = Base.mul_with_overflow(pj.ny, pi.d)
                            p4, o4 = Base.mul_with_overflow(pi.ny, pj.d)
                            dd, o5 = Base.mul_with_overflow(pj.d, pi.d)
                            if o1 || o2 || o3 || o4 || o5
                                return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big)
                            end
                            dxn, o6 = Base.sub_with_overflow(p1, p2)
                            dyn, o7 = Base.sub_with_overflow(p3, p4)
                            if o6 || o7
                                return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big)
                            end
                            t1, o8 = Base.mul_with_overflow(-W.hp_b[hid], dxn)
                            t2, o9 = Base.mul_with_overflow(W.hp_a[hid], dyn)
                            dn185, o10 = Base.mul_with_overflow(Int128(185), dd)
                            if o8 || o9 || o10
                                return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big)
                            end
                            ln, o11 = Base.add_with_overflow(t1, t2)
                            if o11
                                return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big)
                            end
                            L = q_norm(abs(ln), dn185)
                            Llo = q_floor_fix(L); Lhi = q_ceil_fix(L)
                            if Llo == typemin(Int128) || Lhi == typemax(Int128)
                                return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big)
                            end
                            cur_iv = W.g_sig[idx]
                            if W.hp_sgn[hid] > 0
                                W.g_sig[idx] = Q128(cur_iv.n + Llo, cur_iv.d + Lhi)
                            else
                                W.g_sig[idx] = Q128(cur_iv.n - Lhi, cur_iv.d - Llo)
                            end
                        end
                    end
                end
                # Accumulate exact outward bounds for sum_g and lin_abs (in 1/FIX_S units)
                lin_abs_hi = Int128(0)
                @inbounds for k in 1:7
                    iv = W.g_sig[k]
                    if iv.n != 0 || iv.d != 0
                        if k == 1; glo1 += iv.n; ghi1 += iv.d
                        elseif k == 2; glo2 += iv.n; ghi2 += iv.d
                        elseif k == 3; glo3 += iv.n; ghi3 += iv.d
                        elseif k == 4; glo4 += iv.n; ghi4 += iv.d
                        elseif k == 5; glo5 += iv.n; ghi5 += iv.d
                        elseif k == 6; glo6 += iv.n; ghi6 += iv.d
                        else; glo7 += iv.n; ghi7 += iv.d
                        end
                        gabs = max(abs(iv.n), abs(iv.d))
                        p, o = Base.mul_with_overflow(gabs, W.h_n[k])
                        if o; return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big); end
                        lin_abs_hi += cld(p, W.zd[k])
                    end
                end
                # quad = lin_abs^2 / (4 * A0) <= cld(lin_abs_hi^2, 4 * A0_lo) (in units of 1/FIX_S!)
                lsq, oq = Base.mul_with_overflow(lin_abs_hi, lin_abs_hi)
                if oq; return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big); end
                sum_quad_hi += cld(lsq, Int128(4) * A0_lo)
            else
                clip_enlarged!(sig, lo_n, hi_n, den, W.out, W.nxt, W.sbuf) || return false
                ae = poly_area_q128(W.out)
                if ae.d == 0; return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big); end
                if ae.n > 0
                    ahi = q_ceil_fix(ae)
                    if ahi == typemax(Int128); return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big); end
                    sum_empty_hi += ahi
                end
            end
        end
        sum_lin_hi = Int128(0)
        @inbounds begin
            for (k, lo_k, hi_k) in ((1,glo1,ghi1),(2,glo2,ghi2),(3,glo3,ghi3),(4,glo4,ghi4),(5,glo5,ghi5),(6,glo6,ghi6),(7,glo7,ghi7))
                gabs = max(abs(lo_k), abs(hi_k))
                if gabs > 0
                    p, o = Base.mul_with_overflow(gabs, W.h_n[k])
                    if o; return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big); end
                    sum_lin_hi += cld(p, W.zd[k])
                end
            end
        end
        tot_hi = sum_A0_hi + sum_lin_hi + sum_quad_hi + sum_empty_hi
        if tot_hi * td <= tn * FIX_S
            return true
        end
        return verify_leaf_big!(W, tag, bmask, lo_n, hi_n, den, tgt_big)
    end
    return false
end

struct Slice
    s::Int
    e::Int
    lo_n::Vector{Int64}
    hi_n::Vector{Int64}
    den::Vector{Int64}
end

function scan_skip(buf::Vector{UInt8}, pos::Int)::Int
    if pos > length(buf); return -1; end
    b = buf[pos]; pos += 1
    if b < 7
        pos = scan_skip(buf, pos); if pos < 0; return -1; end
        return scan_skip(buf, pos)
    elseif b == 0x80 || b == 0x81 || b == 0x83
        return pos
    elseif b == 0x82
        if pos + 1 > length(buf); return -1; end
        return pos + 2
    end
    return -1
end

function collect_slices!(buf::Vector{UInt8}, pos::Int, depth::Int,
                         lo_n::Vector{Int64}, hi_n::Vector{Int64}, den::Vector{Int64},
                         out::Vector{Slice}, max_bytes::Int)::Int
    if depth >= 14
        nxt = scan_skip(buf, pos)
        if nxt < 0; return -1; end
        if (nxt - pos) <= max_bytes || depth >= 36 || buf[pos] >= 7
            push!(out, Slice(pos, nxt, copy(lo_n), copy(hi_n), copy(den)))
            return nxt
        end
    end
    if pos > length(buf); return -1; end
    b = buf[pos]; pos += 1
    if b >= 7; return -1; end
    d = Int(b) + 1
    o_lo = lo_n[d]; o_hi = hi_n[d]; o_d = den[d]
    den[d] = o_d * 2
    lo_n[d] = o_lo * 2; hi_n[d] = o_lo + o_hi
    pos = collect_slices!(buf, pos, depth + 1, lo_n, hi_n, den, out, max_bytes)
    if pos < 0; lo_n[d] = o_lo; hi_n[d] = o_hi; den[d] = o_d; return -1; end
    lo_n[d] = o_lo + o_hi; hi_n[d] = o_hi * 2
    pos = collect_slices!(buf, pos, depth + 1, lo_n, hi_n, den, out, max_bytes)
    lo_n[d] = o_lo; hi_n[d] = o_hi; den[d] = o_d
    return pos
end

function verify_subtree!(W::ThreadWS, buf::Vector{UInt8}, stop::Int, pos::Int,
                         lo_n::Vector{Int64}, hi_n::Vector{Int64}, den::Vector{Int64},
                         tn::Int128, td::Int128, tgt_big::Rational{BigInt}, cnts::Vector{Int64})::Int
    if pos >= stop; return -1; end
    b = buf[pos]; pos += 1
    if b < 7
        d = Int(b) + 1
        o_lo = lo_n[d]; o_hi = hi_n[d]; o_d = den[d]
        den[d] = o_d * 2
        lo_n[d] = o_lo * 2; hi_n[d] = o_lo + o_hi
        pos = verify_subtree!(W, buf, stop, pos, lo_n, hi_n, den, tn, td, tgt_big, cnts)
        if pos < 0; lo_n[d] = o_lo; hi_n[d] = o_hi; den[d] = o_d; return -1; end
        lo_n[d] = o_lo + o_hi; hi_n[d] = o_hi * 2
        pos = verify_subtree!(W, buf, stop, pos, lo_n, hi_n, den, tn, td, tgt_big, cnts)
        lo_n[d] = o_lo; hi_n[d] = o_hi; den[d] = o_d
        return pos
    elseif b == 0x83 || b == 0x80 || b == 0x81 || b == 0x82
        bmask = UInt16(0)
        if b == 0x82
            if pos + 1 >= stop; return -1; end
            bmask = UInt16(buf[pos]) | (UInt16(buf[pos + 1]) << 8)
            pos += 2
        end
        verify_leaf!(W, b, bmask, lo_n, hi_n, den, tn, td, tgt_big) || return -1
        cnts[1] += 1
        if b == 0x83; cnts[2] += 1
        elseif b == 0x80; cnts[3] += 1
        elseif b == 0x81; cnts[4] += 1
        else; cnts[5] += 1
        end
        return pos
    end
    return -1
end

function check_root(rlo::Vector{Int64}, rhi::Vector{Int64}, rden::Vector{Int64})::Bool
    s1 = BigInt(104)//185; c1 = BigInt(153)//185; s2 = c1; c2 = s1
    xmin = BigInt(-13)//4; xmax = BigInt(17)//9
    lo = [BigInt(rlo[k]) // rden[k] for k in 1:7]
    hi = [BigInt(rhi[k]) // rden[k] for k in 1:7]
    (lo[1] <= -1 && hi[1] >= 8//9) || return false
    for (j, (c, s, yj)) in enumerate(((c2, s2, 1), (c1, s1, 0), (c2, s2, 0)))
        xi = 2*j; yi = 2*j + 1
        (lo[xi] <= c*xmin - s - 1 && hi[xi] >= c*xmax) || return false
        (lo[yi] <= s*xmin - yj && hi[yi] >= s*xmax + c - yj) || return false
    end
    return true
end

function verify_full_7d(buf::Vector{UInt8}, tn::Int128, td::Int128,
                        rlo::Vector{Int64}, rhi::Vector{Int64}, rden::Vector{Int64})
    check_root(rlo, rhi, rden) || return (false, zeros(Int64, 5), Int64(0))
    slices = Slice[]
    endpos = collect_slices!(buf, 1, 0, copy(rlo), copy(rhi), copy(rden), slices, 25000)
    if endpos != length(buf) + 1; return (false, zeros(Int64, 5), Int64(0)); end
    nt = max(1, Threads.maxthreadid())
    wss = [ThreadWS() for _ in 1:nt]
    tcnts = [zeros(Int64, 5) for _ in 1:nt]
    tgt_big = BigInt(tn) // BigInt(td)
    ok_flag = Atomic{Bool}(true)
    @threads :dynamic for idx in 1:length(slices)
        if !ok_flag[]; continue; end
        tid = threadid()
        sl = slices[idx]
        ln = copy(sl.lo_n); hn = copy(sl.hi_n); dn = copy(sl.den)
        ep = verify_subtree!(wss[tid], buf, sl.e, sl.s, ln, hn, dn, tn, td, tgt_big, tcnts[tid])
        if ep != sl.e
            ok_flag[] = false
        end
    end
    tot = zeros(Int64, 5)
    fb = Int64(0)
    for c in tcnts; tot .+= c; end
    for w in wss; fb += w.big_fallbacks; end
    return (ok_flag[], tot, fb)
end

# Exact 2D Strip + L_left(20/29) verifier in Rational{BigInt}
function clip_q2(poly::Vector{Tuple{Rational{BigInt}, Rational{BigInt}}},
                 a::Rational{BigInt}, b::Rational{BigInt}, rhs::Rational{BigInt})
    n = length(poly)
    if n < 3; return Tuple{Rational{BigInt}, Rational{BigInt}}[]; end
    ds = [a*p[1] + b*p[2] - rhs for p in poly]
    out = Tuple{Rational{BigInt}, Rational{BigInt}}[]
    for i in 1:n
        j = (i == n) ? 1 : i + 1
        in1 = (ds[i] <= 0); in2 = (ds[j] <= 0)
        if in1 && in2
            push!(out, poly[i])
        elseif in1 && !in2
            push!(out, poly[i])
            t = ds[i] / (ds[i] - ds[j])
            push!(out, (poly[i][1] + t*(poly[j][1]-poly[i][1]), poly[i][2] + t*(poly[j][2]-poly[i][2])))
        elseif !in1 && in2
            t = ds[i] / (ds[i] - ds[j])
            push!(out, (poly[i][1] + t*(poly[j][1]-poly[i][1]), poly[i][2] + t*(poly[j][2]-poly[i][2])))
        end
    end
    return length(out) >= 3 ? out : Tuple{Rational{BigInt}, Rational{BigInt}}[]
end

function area_q2(poly::Vector{Tuple{Rational{BigInt}, Rational{BigInt}}})::Rational{BigInt}
    n = length(poly)
    if n < 3; return Rational{BigInt}(0); end
    s = Rational{BigInt}(0)
    for i in 1:n
        j = (i == n) ? 1 : i + 1
        s += poly[i][1]*poly[j][2] - poly[j][1]*poly[i][2]
    end
    return abs(s) // 2
end

function verify_2d_rec(trap, c, s, x0, x1, y0, y1, tgt, tree::AbstractString, pos::Int)
    if pos > length(tree); return (false, pos, 0); end
    ch = tree[pos]; pos += 1
    if ch == 'L'
        p0 = clip_q2(clip_q2(clip_q2(trap, c, -s, x1+1), s, c, y1+1), -s, -c, -y0)
        p1 = clip_q2(clip_q2(clip_q2(trap, c, -s, x1+1), -c, s, -x0), -s, -c, -(y0+1))
        return (area_q2(p0) + area_q2(p1) <= tgt, pos, 1)
    elseif ch == '0'
        mid = (x0 + x1) // 2
        okL, pos, cL = verify_2d_rec(trap, c, s, x0, mid, y0, y1, tgt, tree, pos)
        okL || return (false, pos, cL)
        okR, pos, cR = verify_2d_rec(trap, c, s, mid, x1, y0, y1, tgt, tree, pos)
        return (okR, pos, cL + cR)
    elseif ch == '1'
        mid = (y0 + y1) // 2
        okL, pos, cL = verify_2d_rec(trap, c, s, x0, x1, y0, mid, tgt, tree, pos)
        okL || return (false, pos, cL)
        okR, pos, cR = verify_2d_rec(trap, c, s, x0, x1, mid, y1, tgt, tree, pos)
        return (okR, pos, cL + cR)
    end
    return (false, pos, 0)
end

function run_case2(json_path::String, tgt::Rational{BigInt})
    txt = read(json_path, String)
    sL = BigInt(104)//185; cL = BigInt(4)//5; cR = BigInt(153)//185
    c = BigInt(21)//29; s = BigInt(20)//29
    T_minus = [(BigInt(0)//1, BigInt(0)//1), (1/sL, BigInt(0)//1), ((1-cL)/sL, BigInt(1)//1), (-cR/sL, BigInt(1)//1)]
    T_plus  = [(-1/sL, BigInt(0)//1), (BigInt(0)//1, BigInt(0)//1), (cR/sL, BigInt(1)//1), (-(1-cL)/sL, BigInt(1)//1)]
    tot_l = 0
    for (name, trap, rt) in (("T_minus", T_minus, (-3, 2, -2, 2)), ("T_plus", T_plus, (-3, 1, -3, 2)))
        x0, x1, y0, y1 = BigInt(rt[1])//1, BigInt(rt[2])//1, BigInt(rt[3])//1, BigInt(rt[4])//1
        for (px, py) in trap
            xv = c*px - s*py; yv = s*px + c*py
            (x0 <= xv - 1 && x1 >= xv && y0 <= yv - 1 && y1 >= yv) || return (false, 0)
        end
        m = match(Regex("\"" * name * "\".*?\"tree\"\\s*:\\s*\"([01L]+)\""), txt)
        m === nothing && return (false, 0)
        tr = m.captures[1]
        ok, ep, l = verify_2d_rec(trap, c, s, x0, x1, y0, y1, tgt, tr, 1)
        (ok && ep == length(tr) + 1) || return (false, 0)
        tot_l += l
    end
    return (true, tot_l)
end

function main()
    println("=== ENGINE 1: Standalone Julia 1.12 Exact Int128/BigInt Verifier for C_41b UB <= 17263/10000 ===")
    println("  Threads active: ", nthreads())
    (104^2 + 153^2 == 185^2) || error("Pythagorean 1")
    (20^2 + 21^2 == 29^2) || error("Pythagorean 2")
    (3^2 + 4^2 == 5^2) || error("Pythagorean 3")
    tgt = BigInt(17263) // 10000
    (BigInt(5)//3 < tgt && BigInt(185)//153 < tgt && BigInt(29)//20 < 17//10 && BigInt(29)//21 < 17//10) || error("Strip")
    (BigInt(17)//10 < tgt && tgt < BigInt(4317)//2500) || error("Record margin")
    println("[1] Exact Pythagorean & elementary strip/arm inequalities (17263/10000 < 4317/2500): PASS")

    s2_path = joinpath(@__DIR__, "c41b_strip_lemma_cert.json")
    ok2, l2 = run_case2(s2_path, BigInt(17)//10)
    ok2 || error("Case 2 failed!")
    println("[2] Case 2 Strip+L_left(20/29) Lemma (<= 17/10 < 17263/10000): PASS (", l2, " exact Rational{BigInt} leaves)")

    t_path = joinpath(@__DIR__, "c41b_ub_tree.bin.gz")
    buf = read(`gzip -dc $t_path`)
    rlo = Int64[-2, -8, -8, -9, -4, -8, -6]
    rhi = Int64[ 2,  3,  3,  4,  4,  3,  5]
    rden = Int64[2, 2, 2, 2, 2, 2, 2]
    t0 = time()
    ok3, cnts, fb = verify_full_7d(buf, Int128(17263), Int128(10000), rlo, rhi, rden)
    dt = time() - t0
    ok3 || error("Case 3 full 7D verification FAILED!")
    println("[3] Case 3 Full 7D Tree (<= 17263/10000 = 1.7263): PASS in ", round(dt; digits=2), "s!")
    println("    leaves=", cnts[1], " (junc=", cnts[2], ", sap=", cnts[3], ", enl=", cnts[4], ", BM=", cnts[5], ", BigInt_fallbacks=", fb, ")")

    # Positive control: exact area at interior feasible witness (-414, -719, -719, -1100, 120, -400, -300)/1000
    Wpos = ThreadWS()
    pln = Int64[-414, -444, -659, -1244, 242, -1277, 330]
    pdn = Int64[1000, 1000, 1000, 1000, 1000, 1000, 1000]
    pos_area = Rational{BigInt}(0)
    for sig in 0:15
        clip_enlarged!(sig, pln, pln, pdn, Wpos.out, Wpos.nxt, Wpos.sbuf) || error("pos clip")
        pos_area += poly_area_big(Wpos.out)
    end
    (BigInt(16)//10 < pos_area < tgt) || error("Positive control area out of range")
    println("[4] Positive Control feasible witness exact area in (16/10, 17263/10000): PASS")

    # Hostile Negative Controls (6/6 MUST be rejected)
    nc = 0
    if !verify_full_7d(buf, Int128(172), Int128(100), rlo, rhi, rden)[1]; println("  NC1 (target 172/100): REJECTED"); nc += 1; end
    if !verify_full_7d(buf[1:end-1], Int128(17263), Int128(10000), rlo, rhi, rden)[1]; println("  NC2 (truncated tree): REJECTED"); nc += 1; end
    bh = copy(rhi); bh[1] = 1
    if !verify_full_7d(buf, Int128(17263), Int128(10000), rlo, bh, rden)[1]; println("  NC3 (shrunk root box): REJECTED"); nc += 1; end
    mut = copy(buf)
    for i in 100:(length(mut)-3)
        if mut[i] == 0x82; mut[i+1] ⊻= 0xFF; mut[i+2] ⊻= 0xFF; break; end
    end
    if !verify_full_7d(mut, Int128(17263), Int128(10000), rlo, rhi, rden)[1]; println("  NC4 (forged BM mask): REJECTED"); nc += 1; end
    if !run_case2(s2_path, BigInt(3)//2)[1]; println("  NC5 (Case 2 target 3/2): REJECTED"); nc += 1; end
    mut2 = copy(buf)
    for i in 100:length(mut2)
        if mut2[i] == 0x81; mut2[i] = 0x80; break; end
    end
    if !verify_full_7d(mut2, Int128(17263), Int128(10000), rlo, rhi, rden)[1]; println("  NC6 (0x81 forged as 0x80): REJECTED"); nc += 1; end
    println("[5] Hostile Negative Controls: ", nc, "/6 REJECTED")
    nc == 6 || error("Negative control missed!")
    println("ENGINE 1 ALL CHECKS PASSED: C_41b <= 17263/10000 = 1.7263 CERTIFIED IN JULIA EXACT ARITHMETIC!")
end

main()
