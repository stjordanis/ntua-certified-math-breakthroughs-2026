#!/usr/bin/env julia
#=
Engine 2 Independent Pure-Stdlib Julia Verifier for C_100a UB (WR #58).
Density of planar sets avoiding a unit equilateral triangle — 100% UNCONDITIONAL.

Zero-trust design invariants:
  - Pure Julia stdlib ONLY (zero external packages, zero SpecialFunctions, zero JSON.jl).
  - ZERO `@assert`, ZERO `Float16`/`Float32`/`Float64`, ZERO float literals.
  - Strict JSON parser rejecting every floating-point token (., e, E).
  - 100% exact Int64/Int128/BigInt arithmetic for:
      * (1/36) Z[sqrt(33), i*sqrt(3)] coordinate & 132 unit-equilateral-triangle recomputation
      * All 329 E(2) congruence transfers (exact distance matrix + exact w_u*|u| == w_v*|v| cancellation)
      * All 5 auxiliary hypermetrics (exhaustive 2^m verification + exact K, G, W_r aggregation)
      * Overflow-proved (< 2^60) exhaustive exact global probe maxima B_p across ALL admissible subsets
      * Exact BigInt quadratic clearing (G - A)*p^2 + (K + A)*p*q > B*q^2 and p/q < [NW2026-100a]
  - Rigorous 256-bit MPFR directed-rounding (RoundDown/RoundUp) interval arithmetic for global
    Bessel J_0(x) spectral floor H(t) > A on ALL of [0, inf):
      * Alternating power series (N=64) on [0, 32], Watson §7.32 Hankel asymptotic (m=8) on [30, inf)
      * Secant curvature enclosure min(H(a), H(b)) - M*(b-a)^2/8 > A on [0, T0]
      * Analytic Nicholson/Watson tail |J_0(x)| < x^(-1/2) on [T0, inf)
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

# =============================================================================
# 1. Strict Zero-Float JSON Parser
# =============================================================================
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
            ch = txt[pos]; pos = nextind(txt, pos)
            if ch == '"'
                return String(take!(buf))
            elseif ch == '\\'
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
            skip_ws()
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
            skip_ws()
            if txt[pos] == ']'; pos = nextind(txt, pos); return arr; end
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
    skip_ws(); req(pos > n, "trailing tokens")
    return v
end

# =============================================================================
# 2. Directed-Rounding 256-bit MPFR Interval Arithmetic (ZERO Float64!)
# =============================================================================
struct BI
    lo::BigFloat
    hi::BigFloat
end

@inline bf_dn(x::Integer) = BigFloat(x, RoundDown)
@inline bf_up(x::Integer) = BigFloat(x, RoundUp)
@inline bi_int(x::Integer) = BI(bf_dn(x), bf_up(x))

@inline function bi_rat(num::Integer, den::Integer)::BI
    req(den != 0, "bi_rat zero den")
    n = BigInt(num); d = BigInt(den)
    if d < 0; n = -n; d = -d; end
    if n >= 0
        lo = setrounding(BigFloat, RoundDown) do; BigFloat(n, RoundDown) / BigFloat(d, RoundUp); end
        hi = setrounding(BigFloat, RoundUp) do; BigFloat(n, RoundUp) / BigFloat(d, RoundDown); end
    else
        lo = setrounding(BigFloat, RoundDown) do; BigFloat(n, RoundDown) / BigFloat(d, RoundDown); end
        hi = setrounding(BigFloat, RoundUp) do; BigFloat(n, RoundUp) / BigFloat(d, RoundUp); end
    end
    return BI(lo, hi)
end

@inline function bi_add(a::BI, b::BI)::BI
    BI(setrounding(BigFloat, RoundDown) do; a.lo + b.lo; end,
       setrounding(BigFloat, RoundUp) do; a.hi + b.hi; end)
end

@inline function bi_sub(a::BI, b::BI)::BI
    BI(setrounding(BigFloat, RoundDown) do; a.lo - b.hi; end,
       setrounding(BigFloat, RoundUp) do; a.hi - b.lo; end)
end

@inline bi_neg(a::BI)::BI = BI(-a.hi, -a.lo)

@inline function bi_mul(a::BI, b::BI)::BI
    lo = setrounding(BigFloat, RoundDown) do
        min(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    end
    hi = setrounding(BigFloat, RoundUp) do
        max(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    end
    return BI(lo, hi)
end

@inline function bi_sq(a::BI)::BI
    if a.lo >= 0
        return BI(setrounding(BigFloat, RoundDown) do; a.lo * a.lo; end,
                  setrounding(BigFloat, RoundUp) do; a.hi * a.hi; end)
    elseif a.hi <= 0
        return BI(setrounding(BigFloat, RoundDown) do; a.hi * a.hi; end,
                  setrounding(BigFloat, RoundUp) do; a.lo * a.lo; end)
    else
        m = max(-a.lo, a.hi)
        return BI(bf_dn(0), setrounding(BigFloat, RoundUp) do; m * m; end)
    end
end

@inline function bi_scale(a::BI, k::Integer)::BI
    if k >= 0
        kd = bf_dn(k); ku = bf_up(k)
        return BI(setrounding(BigFloat, RoundDown) do; a.lo * (a.lo >= 0 ? kd : ku); end,
                  setrounding(BigFloat, RoundUp) do; a.hi * (a.hi >= 0 ? ku : kd); end)
    else
        return bi_neg(bi_scale(a, -k))
    end
end

@inline function bi_div_pos_int(a::BI, d::Integer)::BI
    req(d > 0, "div_pos_int requires d > 0")
    dd = bf_dn(d); du = bf_up(d)
    lo = setrounding(BigFloat, RoundDown) do; a.lo / (a.lo >= 0 ? du : dd); end
    hi = setrounding(BigFloat, RoundUp) do; a.hi / (a.hi >= 0 ? dd : du); end
    return BI(lo, hi)
end

@inline function bi_inv_pos(a::BI)::BI
    req(a.lo > 0, "bi_inv_pos requires lo > 0")
    one_bf = bf_dn(1)
    lo = setrounding(BigFloat, RoundDown) do; one_bf / a.hi; end
    hi = setrounding(BigFloat, RoundUp) do; one_bf / a.lo; end
    return BI(lo, hi)
end

@inline function bi_sqrt(a::BI)::BI
    req(a.hi >= 0, "bi_sqrt negative")
    lo = a.lo <= 0 ? bf_dn(0) : setrounding(BigFloat, RoundDown) do; sqrt(a.lo); end
    hi = setrounding(BigFloat, RoundUp) do; sqrt(a.hi); end
    return BI(lo, hi)
end

function compute_pi_bi()::BI
    function atan_inv(q::Int, terms::Int)::BI
        acc = bi_int(0)
        q2 = BigInt(q) * BigInt(q)
        qp = BigInt(q)
        for k in 0:(terms - 1)
            t = bi_rat(1, BigInt(2 * k + 1) * qp)
            acc = iseven(k) ? bi_add(acc, t) : bi_sub(acc, t)
            qp *= q2
        end
        rem = bi_rat(1, BigInt(2 * terms + 1) * qp)
        if iseven(terms)
            return BI(acc.lo, setrounding(BigFloat, RoundUp) do; acc.hi + rem.hi; end)
        else
            return BI(setrounding(BigFloat, RoundDown) do; acc.lo - rem.hi; end, acc.hi)
        end
    end
    return bi_sub(bi_scale(atan_inv(5, 60), 16), bi_scale(atan_inv(239, 22), 4))
end

const PI_BI = compute_pi_bi()
const PI_HALF_BI = bi_div_pos_int(PI_BI, 2)
const PI_QTR_BI = bi_div_pos_int(PI_BI, 4)
const TWO_OVER_PI_BI = bi_scale(bi_inv_pos(PI_BI), 2)

function build_tables()
    hankel = BI[]
    num = BigInt(1); den = BigInt(1)
    for n in 0:17
        push!(hankel, bi_rat(num, den))
        odd = BigInt(2 * n + 1)
        num *= odd * odd
        den *= BigInt(n + 1) * BigInt(8)
    end
    f2k = BI[]; f = BigInt(1)
    for k in 0:13
        if k > 0; f *= BigInt(2 * k - 1) * BigInt(2 * k); end
        push!(f2k, bi_rat(1, f))
    end
    f2k1 = BI[]; f = BigInt(1)
    for k in 0:13
        if k > 0; f *= BigInt(2 * k) * BigInt(2 * k + 1); end
        push!(f2k1, bi_rat(1, f))
    end
    return hankel, f2k, f2k1
end

const HANKEL_C, FACT_INV_2K, FACT_INV_2K1 = build_tables()

function cos_sin_bi(theta::BI)::Tuple{BI, BI}
    mid = (theta.lo + theta.hi) / bf_dn(2)
    pih_mid = (PI_HALF_BI.lo + PI_HALF_BI.hi) / bf_dn(2)
    k = round(BigInt, mid / pih_mid)
    u = bi_sub(theta, bi_scale(PI_HALF_BI, k))
    u2 = bi_sq(u)
    u2_pow = bi_int(1)
    c_acc = bi_int(0)
    s_acc = bi_int(0)
    for j in 0:11
        ct = bi_mul(u2_pow, FACT_INV_2K[j + 1])
        st = bi_mul(u2_pow, FACT_INV_2K1[j + 1])
        if iseven(j)
            c_acc = bi_add(c_acc, ct)
            s_acc = bi_add(s_acc, st)
        else
            c_acc = bi_sub(c_acc, ct)
            s_acc = bi_sub(s_acc, st)
        end
        u2_pow = bi_mul(u2_pow, u2)
    end
    c_rem = bi_mul(u2_pow, FACT_INV_2K[13]).hi
    u_abs_hi = max(abs(u.lo), abs(u.hi))
    s_rem = bi_mul(bi_mul(u2_pow, BI(bf_dn(0), u_abs_hi)), FACT_INV_2K1[13]).hi
    c_u = BI(setrounding(BigFloat, RoundDown) do; c_acc.lo - c_rem; end,
             setrounding(BigFloat, RoundUp) do; c_acc.hi + c_rem; end)
    su0 = bi_mul(u, s_acc)
    s_u = BI(setrounding(BigFloat, RoundDown) do; su0.lo - s_rem; end,
             setrounding(BigFloat, RoundUp) do; su0.hi + s_rem; end)
    r = mod(k, BigInt(4))
    if r == 0; return c_u, s_u; end
    if r == 1; return bi_neg(s_u), c_u; end
    if r == 2; return bi_neg(c_u), bi_neg(s_u); end
    return s_u, bi_neg(c_u)
end

function j0_series_bi(x::BI)::BI
    z = bi_sq(bi_div_pos_int(x, 2))
    acc = bi_int(1)
    term = bi_int(1)
    for k in 1:64
        term = bi_div_pos_int(bi_mul(term, z), k * k)
        acc = isodd(k) ? bi_sub(acc, term) : bi_add(acc, term)
    end
    rem = bi_div_pos_int(bi_mul(term, z), 65 * 65)
    return BI(setrounding(BigFloat, RoundDown) do; acc.lo - rem.hi; end, acc.hi)
end

function j0_hankel_bi(x::BI)::BI
    inv_x = bi_inv_pos(x)
    inv_x2 = bi_sq(inv_x)
    p_acc = bi_int(0)
    q_acc = bi_int(0)
    xp = bi_int(1)
    for k in 0:7
        pt = bi_mul(HANKEL_C[2 * k + 1], xp)
        qt = bi_mul(HANKEL_C[2 * k + 2], bi_mul(xp, inv_x))
        if iseven(k)
            p_acc = bi_add(p_acc, pt)
            q_acc = bi_sub(q_acc, qt)
        else
            p_acc = bi_sub(p_acc, pt)
            q_acc = bi_add(q_acc, qt)
        end
        xp = bi_mul(xp, inv_x2)
    end
    rem_p = bi_mul(HANKEL_C[17], xp).hi
    rem_q = bi_mul(HANKEL_C[18], bi_mul(xp, inv_x)).hi
    P_iv = BI(p_acc.lo, setrounding(BigFloat, RoundUp) do; p_acc.hi + rem_p; end)
    Q_iv = BI(setrounding(BigFloat, RoundDown) do; q_acc.lo - rem_q; end, q_acc.hi)
    amp = bi_sqrt(bi_mul(TWO_OVER_PI_BI, inv_x))
    c_iv, s_iv = cos_sin_bi(bi_sub(x, PI_QTR_BI))
    return bi_mul(amp, bi_sub(bi_mul(P_iv, c_iv), bi_mul(Q_iv, s_iv)))
end

function j0_bi(x::BI)::BI
    if x.hi <= bf_dn(30)
        return j0_series_bi(x)
    elseif x.lo >= bf_up(30)
        return j0_hankel_bi(x)
    elseif x.hi <= bf_dn(32)
        return j0_series_bi(x)
    else
        throw(VerifError("wide interval straddling 30..32"))
    end
end

# =============================================================================
# 3. Exact (1/36) Z[sqrt(33), i*sqrt(3)] Algebra & Hypermetrics (100% BigInt!)
# =============================================================================
@inline function dist2_q33(p::NTuple{4, BigInt}, q::NTuple{4, BigInt})::Tuple{BigInt, BigInt}
    da = p[1] - q[1]; db = p[2] - q[2]; dc = p[3] - q[3]; dd = p[4] - q[4]
    return (da*da + BigInt(33)*db*db + BigInt(3)*dc*dc + BigInt(99)*dd*dd, BigInt(2)*(da*db + BigInt(3)*dc*dd))
end

function sqrt_rat_key_int(num::BigInt, den::BigInt)::Tuple{String, BigInt, BigInt}
    req(num > 0 && den > 0, "non-positive distance squared")
    g = gcd(num, den)
    num = div(num, g); den = div(den, g)
    sn = isqrt(num); sd = isqrt(den)
    if sn * sn == num && sd * sd == den
        return ("rat", sn, sd)
    end
    return ("sqrt_rat", num, den)
end

function radius_to_bi(dk::Tuple{String, BigInt, BigInt}, sqrt33::BI)::BI
    kind, a, b = dk
    if kind == "q33"
        val = bi_add(bi_int(a), bi_scale(sqrt33, b))
        req(val.lo > 0, "non-positive q33 radius")
        return bi_div_pos_int(bi_sqrt(val), 36)
    elseif kind == "rat"
        req(a > 0 && b > 0, "bad rat radius")
        return bi_rat(a, b)
    elseif kind == "sqrt_rat"
        req(a > 0 && b > 0, "bad sqrt_rat radius")
        return bi_sqrt(bi_rat(a, b))
    else
        throw(VerifError("unknown radius kind: " * kind))
    end
end

# =============================================================================
# 4. Exact Exhaustive Int64 Bucket-Merged Probe Maximizer
# =============================================================================
function pack_wing_buckets(w_masks::Vector{Int}, max_bits::Int)
    uniq = sort(collect(Set(w_masks)); by = m -> -count_ones(m))
    buckets = Int[]
    assign = Dict{Int, Int}()
    for m in uniq
        best_i = 0; best_sz = 999
        for (i, b) in enumerate(buckets)
            sz = count_ones(b | m)
            if sz <= max_bits && sz < best_sz
                best_sz = sz; best_i = i
            end
        end
        if best_i > 0
            buckets[best_i] |= m
            assign[m] = best_i
        else
            push!(buckets, m)
            assign[m] = length(buckets)
        end
    end
    return buckets, assign
end

struct WingTransferGroup
    bkt_idx::Int
    sub_size::Int
    expand_idx::Vector{Int}       # length = 2^|bkt|, maps bkt_state -> sub_state (1-based)
    terms::Vector{Tuple{Vector{Int}, Vector{Int128}}}  # (c_pat_for_each_core_idx, tbl_flat)
end

function build_wing_buckets(tr_side::Vector{Tuple{Vector{Int128}, Vector{Int}, Int, Vector{Int}}},
                            w_adm::Vector{Int}, max_bits::Int)
    # tr_side entries: (tbl, c_pat_vec, w_mask_bits, w_bit_positions_in_verts)
    if isempty(tr_side)
        return Int[], Vector{Vector{Int}}(), WingTransferGroup[]
    end
    w_masks = [t[3] for t in tr_side]
    buckets, assign = pack_wing_buckets(w_masks, max_bits)
    # Map each bucket to ordered bit list and w_adm -> bucket state (1-based)
    bkt_bits = Vector{Vector{Int}}(undef, length(buckets))
    bkt_widx = Vector{Vector{Int}}(undef, length(buckets))
    for (bi, bm) in enumerate(buckets)
        bits = Int[]
        for b in 0:30
            if ((bm >> b) & 1) == 1
                push!(bits, b)
            end
        end
        bkt_bits[bi] = bits
        widx = Vector{Int}(undef, length(w_adm))
        for (wi, wm) in enumerate(w_adm)
            st = 0
            for (pos, bit) in enumerate(bits)
                if ((wm >> bit) & 1) == 1
                    st |= (1 << (pos - 1))
                end
            end
            widx[wi] = st + 1
        end
        bkt_widx[bi] = widx
    end

    # Group transfers by identical ordered w_bit_positions (Wait: group by (w_mask, w_ordered_bits))
    by_wkey = Dict{Tuple{Int, Vector{Int}}, Vector{Int}}()
    for (ti, t) in enumerate(tr_side)
        k = (t[3], t[4])
        if !haskey(by_wkey, k); by_wkey[k] = Int[]; end
        push!(by_wkey[k], ti)
    end

    groups = WingTransferGroup[]
    for ((wm, w_bits_ord), tidxs) in by_wkey
        bi = assign[wm]
        bb = bkt_bits[bi]
        pos_in_bkt = [findfirst(==(bit), bb) - 1 for bit in w_bits_ord]
        bkt_sz = 1 << length(bb)
        sub_sz = 1 << length(w_bits_ord)
        exp_idx = Vector{Int}(undef, bkt_sz)
        for bs in 0:(bkt_sz - 1)
            ss = 0
            for (k, p) in enumerate(pos_in_bkt)
                if ((bs >> p) & 1) == 1
                    ss |= (1 << (k - 1))
                end
            end
            exp_idx[bs + 1] = ss + 1
        end
        terms = Tuple{Vector{Int}, Vector{Int128}}[]
        for ti in tidxs
            tbl_orig, c_pat_vec, _, _ = tr_side[ti]
            # Note: tbl_orig is indexed by full pattern; re-pack as (c_pat -> slice of length sub_sz)
            # In tr_side, we already compacted tbl_orig to layout [c_pat_idx * sub_sz + w_sub_idx]!
            push!(terms, (c_pat_vec, tbl_orig))
        end
        push!(groups, WingTransferGroup(bi, sub_sz, exp_idx, terms))
    end
    return [1 << length(b) for b in bkt_bits], bkt_widx, groups
end

function verify_probe_exact(probe::Dict{String, Any},
                            probe_tr_specs::Vector{Tuple{Int128, Vector{Int}, Vector{Tuple{Int, Int128}}}},
                            claimed_B::Int128, claimed_mask::Int64)
    n = Int(probe["n"]); nC = Int(probe["nC"]); nL = Int(probe["nL"]); nR = Int(probe["nR"])
    req(n == nC + nL + nR && n <= 62, "bad probe dimensions")
    coords_raw = probe["coords"]
    req(length(coords_raw) == n, "coords length mismatch")
    coords = Vector{NTuple{4, BigInt}}(undef, n)
    for i in 1:n
        pt = coords_raw[i]
        req(pt isa Vector && length(pt) == 4 && all(c isa BigInt for c in pt), "bad coord tuple")
        coords[i] = (pt[1]::BigInt, pt[2]::BigInt, pt[3]::BigInt, pt[4]::BigInt)
    end
    req(length(Set(coords)) == n, "duplicate probe coordinates")

    dmat = [dist2_q33(coords[i], coords[j]) for i in 1:n, j in 1:n]
    unit_adj = [dmat[i, j] == (BigInt(1296), BigInt(0)) for i in 1:n, j in 1:n]
    tris = NTuple{3, Int}[]
    for i in 1:n, j in (i+1):n
        if unit_adj[i, j]
            for k in (j+1):n
                if unit_adj[i, k] && unit_adj[j, k]
                    push!(tris, (i - 1, j - 1, k - 1)) # 0-based vertex indices
                end
            end
        end
    end

    sing = Int128[]
    for x in probe["sing"]
        req(x isa BigInt && abs(x) < (BigInt(1) << 60), "sing weight invalid or exceeds 2^60")
        push!(sing, Int128(x))
    end
    req(length(sing) == n, "sing length mismatch")
    pair_mat = zeros(Int128, n, n)
    abs_pair = BigInt(0)
    for pr in probe["pairs"]
        i = Int(pr[1]); j = Int(pr[2]); w_big = pr[3]::BigInt
        req(abs(w_big) < (BigInt(1) << 60), "pair weight exceeds 2^60")
        w = Int128(w_big)
        req(0 <= i < j < n, "bad pair index")
        req(!((nC <= i < nC + nL) && (j >= nC + nL)), "cross-wing pair forbidden")
        req(pair_mat[i + 1, j + 1] == 0, "duplicate pair")
        pair_mat[i + 1, j + 1] = w
        pair_mat[j + 1, i + 1] = w
        abs_pair += abs(w_big)
    end

    abs_sing = sum(abs(BigInt(x)) for x in sing)
    abs_tr = BigInt(0)
    for (sgn, verts, entries) in probe_tr_specs
        mx = BigInt(0)
        for (_, iv) in entries
            v = abs(BigInt(sgn) * BigInt(iv))
            if v > mx; mx = v; end
        end
        abs_tr += mx
    end
    req(abs_sing + abs_pair + abs_tr < (BigInt(1) << 60), "overflow guard triggered (>= 2^60)")

    # Verify witness mask first (0 unit triangles & exact evaluation == claimed_B)
    req(claimed_mask >= 0 && (claimed_mask >> n) == 0, "argmax_mask out of range")
    for (a, b, c) in tris
        req(!((((claimed_mask >> a) & 1) == 1) && (((claimed_mask >> b) & 1) == 1) && (((claimed_mask >> c) & 1) == 1)),
            "argmax_mask contains unit equilateral triangle")
    end
    wit_val = BigInt(0)
    for i in 0:(n - 1)
        if ((claimed_mask >> i) & 1) == 1
            wit_val += BigInt(sing[i + 1])
            for j in (i + 1):(n - 1)
                if ((claimed_mask >> j) & 1) == 1
                    wit_val += BigInt(pair_mat[i + 1, j + 1])
                end
            end
        end
    end
    for (sgn, verts, entries) in probe_tr_specs
        pat = 0
        for (bp, v) in enumerate(verts)
            if ((claimed_mask >> v) & 1) == 1
                pat |= (1 << (bp - 1))
            end
        end
        for (ep, iv) in entries
            if ep == pat
                wit_val += BigInt(sgn) * BigInt(iv)
            end
        end
    end
    req(wit_val == BigInt(claimed_B), "argmax_mask evaluation does not equal claimed B_p")

    # Partition triangles into Core, WingL, WingR, 2c1w, 1c2w, cross
    c_tris = NTuple{3, Int}[]; l_only = NTuple{3, Int}[]; r_only = NTuple{3, Int}[]
    L_2c1w = NTuple{3, Int}[]; L_1c2w = NTuple{3, Int}[]
    R_2c1w = NTuple{3, Int}[]; R_1c2w = NTuple{3, Int}[]
    cross_raw = NTuple{3, Int}[]
    for (a, b, c) in tris
        inC = Int(a < nC) + Int(b < nC) + Int(c < nC)
        inL = Int(nC <= a < nC + nL) + Int(nC <= b < nC + nL) + Int(nC <= c < nC + nL)
        inR = Int(a >= nC + nL) + Int(b >= nC + nL) + Int(c >= nC + nL)
        if inC == 3; push!(c_tris, (a, b, c))
        elseif inR == 0
            if inL == 3; push!(l_only, (a - nC, b - nC, c - nC))
            elseif inC == 2; push!(L_2c1w, (a, b, c - nC))
            else; push!(L_1c2w, (a, b - nC, c - nC)); end
        elseif inL == 0
            if inR == 3; push!(r_only, (a - nC - nL, b - nC - nL, c - nC - nL))
            elseif inC == 2; push!(R_2c1w, (a, b, c - nC - nL))
            else; push!(R_1c2w, (a, b - nC - nL, c - nC - nL)); end
        else
            push!(cross_raw, (a, b, c))
        end
    end

    bL_loc = sort(collect(Set(v - nC for t in cross_raw for v in t if nC <= v < nC + nL)))
    bR_loc = sort(collect(Set(v - nC - nL for t in cross_raw for v in t if v >= nC + nL)))
    bL_map = Dict(v => i - 1 for (i, v) in enumerate(bL_loc))
    bR_map = Dict(v => i - 1 for (i, v) in enumerate(bR_loc))
    nBL = length(bL_loc); nBR = length(bR_loc)
    cross_tris = NTuple{3, Int}[]
    for (a, b, c) in cross_raw
        cbit = -1; mL = 0; mR = 0
        for v in (a, b, c)
            if v < nC; cbit = v
            elseif v < nC + nL; mL |= (1 << bL_map[v - nC])
            else; mR |= (1 << bR_map[v - nC - nL]); end
        end
        push!(cross_tris, (cbit, mL, mR))
    end

    # Enumerate admissible Core, WingL, WingR masks
    core_adm = Int[]
    for cm in 0:((1 << nC) - 1)
        ok = true
        for (a, b, c) in c_tris
            tm = (1 << a) | (1 << b) | (1 << c)
            if (cm & tm) == tm; ok = false; break; end
        end
        if ok; push!(core_adm, cm); end
    end
    wL_adm = Int[]
    for lm in 0:((1 << nL) - 1)
        ok = true
        for (a, b, c) in l_only
            tm = (1 << a) | (1 << b) | (1 << c)
            if (lm & tm) == tm; ok = false; break; end
        end
        if ok; push!(wL_adm, lm); end
    end
    wR_adm = Int[]
    for rm in 0:((1 << nR) - 1)
        ok = true
        for (a, b, c) in r_only
            tm = (1 << a) | (1 << b) | (1 << c)
            if (rm & tm) == tm; ok = false; break; end
        end
        if ok; push!(wR_adm, rm); end
    end

    nCore = length(core_adm); nWL = length(wL_adm); nWR = length(wR_adm)
    wL_bm = Vector{Int}(undef, nWL)
    for (wi, lm) in enumerate(wL_adm)
        bm = 0
        for (idx, loc) in enumerate(bL_loc)
            if ((lm >> loc) & 1) == 1; bm |= (1 << (idx - 1)); end
        end
        wL_bm[wi] = bm + 1
    end
    wR_bm = Vector{Int}(undef, nWR)
    for (wi, rm) in enumerate(wR_adm)
        bm = 0
        for (idx, loc) in enumerate(bR_loc)
            if ((rm >> loc) & 1) == 1; bm |= (1 << (idx - 1)); end
        end
        wR_bm[wi] = bm + 1
    end

    # Base scores for core, wL, wR (exact Int128, overflow-impossible under < 2^60 guard)
    c_scores = zeros(Int128, nCore)
    for (ci, cm) in enumerate(core_adm)
        s = Int128(0)
        for i in 0:(nC - 1)
            if ((cm >> i) & 1) == 1
                s += sing[i + 1]
                for j in (i + 1):(nC - 1)
                    if ((cm >> j) & 1) == 1; s += pair_mat[i + 1, j + 1]; end
                end
            end
        end
        c_scores[ci] = s
    end

    wL_base = zeros(Int128, nWL)
    for (wi, lm) in enumerate(wL_adm)
        s = Int128(0)
        for i in 0:(nL - 1)
            if ((lm >> i) & 1) == 1
                s += sing[nC + i + 1]
                for j in (i + 1):(nL - 1)
                    if ((lm >> j) & 1) == 1; s += pair_mat[nC + i + 1, nC + j + 1]; end
                end
            end
        end
        wL_base[wi] = s
    end

    wR_base = zeros(Int128, nWR)
    for (wi, rm) in enumerate(wR_adm)
        s = Int128(0)
        for i in 0:(nR - 1)
            if ((rm >> i) & 1) == 1
                s += sing[nC + nL + i + 1]
                for j in (i + 1):(nR - 1)
                    if ((rm >> j) & 1) == 1; s += pair_mat[nC + nL + i + 1, nC + nL + j + 1]; end
                end
            end
        end
        wR_base[wi] = s
    end

    # Split transfers into C-only, L-only, R-only, CL, CR
    trL_raw = Tuple{Vector{Int128}, Vector{Int}, Int, Vector{Int}}[]
    trR_raw = Tuple{Vector{Int128}, Vector{Int}, Int, Vector{Int}}[]
    for (sgn, verts, entries) in probe_tr_specs
        k = length(verts)
        c_pos = Int[]; c_verts = Int[]
        l_pos = Int[]; l_verts = Int[]
        r_pos = Int[]; r_verts = Int[]
        for (bp, v) in enumerate(verts)
            req(0 <= v < n, "transfer vertex out of probe range")
            if v < nC; push!(c_pos, bp - 1); push!(c_verts, v)
            elseif v < nC + nL; push!(l_pos, bp - 1); push!(l_verts, v - nC)
            else; push!(r_pos, bp - 1); push!(r_verts, v - nC - nL); end
        end
        req(!(!isempty(l_verts) && !isempty(r_verts)), "transfer crosses wings")
        if isempty(l_verts) && isempty(r_verts)
            tbl = zeros(Int128, 1 << k)
            for (ep, iv) in entries; tbl[ep + 1] += sgn * iv; end
            for (ci, cm) in enumerate(core_adm)
                pat = 0
                for (bp, v) in enumerate(verts)
                    if ((cm >> v) & 1) == 1; pat |= (1 << (bp - 1)); end
                end
                c_scores[ci] += tbl[pat + 1]
            end
        elseif isempty(c_verts) && !isempty(l_verts)
            tbl = zeros(Int128, 1 << k)
            for (ep, iv) in entries; tbl[ep + 1] += sgn * iv; end
            for (wi, lm) in enumerate(wL_adm)
                pat = 0
                for (bp, v) in enumerate(l_verts)
                    if ((lm >> v) & 1) == 1; pat |= (1 << (bp - 1)); end
                end
                wL_base[wi] += tbl[pat + 1]
            end
        elseif isempty(c_verts) && !isempty(r_verts)
            tbl = zeros(Int128, 1 << k)
            for (ep, iv) in entries; tbl[ep + 1] += sgn * iv; end
            for (wi, rm) in enumerate(wR_adm)
                pat = 0
                for (bp, v) in enumerate(r_verts)
                    if ((rm >> v) & 1) == 1; pat |= (1 << (bp - 1)); end
                end
                wR_base[wi] += tbl[pat + 1]
            end
        elseif !isempty(l_verts)
            # Re-index table to [c_sub * (2^|l_verts|) + w_sub + 1]
            sub_sz = 1 << length(l_verts)
            c_sz = 1 << length(c_verts)
            packed = zeros(Int128, c_sz * sub_sz)
            for (ep, iv) in entries
                cs = 0
                for (i, bp) in enumerate(c_pos)
                    if ((ep >> bp) & 1) == 1; cs |= (1 << (i - 1)); end
                end
                ws = 0
                for (i, bp) in enumerate(l_pos)
                    if ((ep >> bp) & 1) == 1; ws |= (1 << (i - 1)); end
                end
                packed[cs * sub_sz + ws + 1] += sgn * iv
            end
            c_pat_vec = Vector{Int}(undef, nCore)
            for (ci, cm) in enumerate(core_adm)
                cs = 0
                for (i, v) in enumerate(c_verts)
                    if ((cm >> v) & 1) == 1; cs |= (1 << (i - 1)); end
                end
                c_pat_vec[ci] = cs * sub_sz
            end
            wm = 0
            for v in l_verts; wm |= (1 << v); end
            push!(trL_raw, (packed, c_pat_vec, wm, l_verts))
        else
            sub_sz = 1 << length(r_verts)
            c_sz = 1 << length(c_verts)
            packed = zeros(Int128, c_sz * sub_sz)
            for (ep, iv) in entries
                cs = 0
                for (i, bp) in enumerate(c_pos)
                    if ((ep >> bp) & 1) == 1; cs |= (1 << (i - 1)); end
                end
                ws = 0
                for (i, bp) in enumerate(r_pos)
                    if ((ep >> bp) & 1) == 1; ws |= (1 << (i - 1)); end
                end
                packed[cs * sub_sz + ws + 1] += sgn * iv
            end
            c_pat_vec = Vector{Int}(undef, nCore)
            for (ci, cm) in enumerate(core_adm)
                cs = 0
                for (i, v) in enumerate(c_verts)
                    if ((cm >> v) & 1) == 1; cs |= (1 << (i - 1)); end
                end
                c_pat_vec[ci] = cs * sub_sz
            end
            wm = 0
            for v in r_verts; wm |= (1 << v); end
            push!(trR_raw, (packed, c_pat_vec, wm, r_verts))
        end
    end

    # Pack WingL and WingR transfers into compact buckets!
    mb = nL <= 11 ? 8 : (nL <= 13 ? 9 : 10)
    bkt_szL, bkt_widxL, grpL = build_wing_buckets(trL_raw, wL_adm, mb)
    bkt_szR, bkt_widxR, grpR = build_wing_buckets(trR_raw, wR_adm, mb)
    nBL_bkt = length(bkt_szL); nBR_bkt = length(bkt_szR)
    bkt_bufL = [zeros(Int128, sz) for sz in bkt_szL]
    bkt_bufR = [zeros(Int128, sz) for sz in bkt_szR]

    # Split linear core->wing into two half-wing lookup tables per wing for O(2) adds!
    halfL = div(nL, 2); maskL1 = (1 << halfL) - 1
    linL1 = zeros(Int128, 1 << halfL); linL2 = zeros(Int128, 1 << (nL - halfL))
    wL_lo = Int[(lm & maskL1) + 1 for lm in wL_adm]
    wL_hi = Int[(lm >> halfL) + 1 for lm in wL_adm]

    halfR = div(nR, 2); maskR1 = (1 << halfR) - 1
    linR1 = zeros(Int128, 1 << halfR); linR2 = zeros(Int128, 1 << (nR - halfR))
    wR_lo = Int[(rm & maskR1) + 1 for rm in wR_adm]
    wR_hi = Int[(rm >> halfR) + 1 for rm in wR_adm]

    n_bL_st = 1 << nBL; n_bR_st = 1 << nBR
    bestL = Vector{Int128}(undef, n_bL_st)
    bestR = Vector{Int128}(undef, n_bR_st)
    hasL = Vector{Bool}(undef, n_bL_st)
    hasR = Vector{Bool}(undef, n_bR_st)
    actL = Int[]; actR = Int[]
    has_global = false
    global_max = Int128(0)
    lin_vecL = zeros(Int128, nL)
    lin_vecR = zeros(Int128, nR)

    for ci in 1:nCore
        cm = core_adm[ci]
        cs = c_scores[ci]

        # 1. WingL linear half-tables
        fill!(lin_vecL, Int128(0))
        for c in 0:(nC - 1)
            if ((cm >> c) & 1) == 1
                for i in 1:nL; lin_vecL[i] += pair_mat[c + 1, nC + i]; end
            end
        end
        linL1[1] = Int128(0)
        for b in 0:(halfL - 1)
            w = lin_vecL[b + 1]; step = 1 << b
            @inbounds for s in 1:step; linL1[s + step] = linL1[s] + w; end
        end
        linL2[1] = Int128(0)
        for b in 0:(nL - halfL - 1)
            w = lin_vecL[halfL + b + 1]; step = 1 << b
            @inbounds for s in 1:step; linL2[s + step] = linL2[s] + w; end
        end

        # Fill WingL transfer buckets
        for bi in 1:nBL_bkt; fill!(bkt_bufL[bi], Int128(0)); end
        for g in grpL
            buf = bkt_bufL[g.bkt_idx]
            exp_i = g.expand_idx
            # Sum all terms in this group into a small sub-array, then scatter
            sub = zeros(Int128, g.sub_size)
            for (c_pat_v, packed) in g.terms
                off = c_pat_v[ci]
                @inbounds for s in 1:g.sub_size; sub[s] += packed[off + s]; end
            end
            @inbounds for bs in 1:length(buf); buf[bs] += sub[exp_i[bs]]; end
        end

        # Filter admissible WingL & take bucket maxima
        forbL = 0
        for (c1, c2, w) in L_2c1w
            if ((cm >> c1) & 1) == 1 && ((cm >> c2) & 1) == 1; forbL |= (1 << w); end
        end
        eL_pairs = Int[]
        for (c1, w1, w2) in L_1c2w
            if ((cm >> c1) & 1) == 1; push!(eL_pairs, (1 << w1) | (1 << w2)); end
        end

        fill!(hasL, false)
        @inbounds for wi in 1:nWL
            lm = wL_adm[wi]
            if (lm & forbL) != 0; continue; end
            ok = true
            for pm in eL_pairs
                if (lm & pm) == pm; ok = false; break; end
            end
            if !ok; continue; end
            s = wL_base[wi] + linL1[wL_lo[wi]] + linL2[wL_hi[wi]]
            for bi in 1:nBL_bkt
                s += bkt_bufL[bi][bkt_widxL[bi][wi]]
            end
            bm = wL_bm[wi]
            if !hasL[bm] || s > bestL[bm]
                hasL[bm] = true; bestL[bm] = s
            end
        end

        empty!(actL)
        for bm in 1:n_bL_st
            if hasL[bm]; push!(actL, bm); end
        end
        if isempty(actL); continue; end

        # 2. WingR linear half-tables
        fill!(lin_vecR, Int128(0))
        for c in 0:(nC - 1)
            if ((cm >> c) & 1) == 1
                for i in 1:nR; lin_vecR[i] += pair_mat[c + 1, nC + nL + i]; end
            end
        end
        linR1[1] = Int128(0)
        for b in 0:(halfR - 1)
            w = lin_vecR[b + 1]; step = 1 << b
            @inbounds for s in 1:step; linR1[s + step] = linR1[s] + w; end
        end
        linR2[1] = Int128(0)
        for b in 0:(nR - halfR - 1)
            w = lin_vecR[halfR + b + 1]; step = 1 << b
            @inbounds for s in 1:step; linR2[s + step] = linR2[s] + w; end
        end

        for bi in 1:nBR_bkt; fill!(bkt_bufR[bi], Int128(0)); end
        for g in grpR
            buf = bkt_bufR[g.bkt_idx]
            exp_i = g.expand_idx
            sub = zeros(Int128, g.sub_size)
            for (c_pat_v, packed) in g.terms
                off = c_pat_v[ci]
                @inbounds for s in 1:g.sub_size; sub[s] += packed[off + s]; end
            end
            @inbounds for bs in 1:length(buf); buf[bs] += sub[exp_i[bs]]; end
        end

        forbR = 0
        for (c1, c2, w) in R_2c1w
            if ((cm >> c1) & 1) == 1 && ((cm >> c2) & 1) == 1; forbR |= (1 << w); end
        end
        eR_pairs = Int[]
        for (c1, w1, w2) in R_1c2w
            if ((cm >> c1) & 1) == 1; push!(eR_pairs, (1 << w1) | (1 << w2)); end
        end

        fill!(hasR, false)
        @inbounds for wi in 1:nWR
            rm = wR_adm[wi]
            if (rm & forbR) != 0; continue; end
            ok = true
            for pm in eR_pairs
                if (rm & pm) == pm; ok = false; break; end
            end
            if !ok; continue; end
            s = wR_base[wi] + linR1[wR_lo[wi]] + linR2[wR_hi[wi]]
            for bi in 1:nBR_bkt
                s += bkt_bufR[bi][bkt_widxR[bi][wi]]
            end
            bm = wR_bm[wi]
            if !hasR[bm] || s > bestR[bm]
                hasR[bm] = true; bestR[bm] = s
            end
        end

        empty!(actR)
        for bm in 1:n_bR_st
            if hasR[bm]; push!(actR, bm); end
        end
        if isempty(actR); continue; end

        # 3. Combine compatible (bL, bR) buckets subject to active cross-wing triangles
        act_cross = Tuple{Int, Int}[]
        for (cbit, mL, mR) in cross_tris
            if cbit < 0 || ((cm >> cbit) & 1) == 1
                push!(act_cross, (mL, mR))
            end
        end
        if isempty(act_cross)
            mxL = maximum(bestL[b] for b in actL)
            mxR = maximum(bestR[b] for b in actR)
            cand = cs + mxL + mxR
            if !has_global || cand > global_max
                has_global = true; global_max = cand
            end
        else
            mxL = maximum(bestL[b] for b in actL)
            mxR = maximum(bestR[b] for b in actR)
            if has_global && cs + mxL + mxR <= global_max; continue; end
            @inbounds for bL in actL
                bLm = bL - 1; sL = bestL[bL]
                if has_global && cs + sL + mxR <= global_max; continue; end
                for bR in actR
                    bRm = bR - 1
                    cand = cs + sL + bestR[bR]
                    if has_global && cand <= global_max; continue; end
                    ok = true
                    for (mL, mR) in act_cross
                        if (bLm & mL) == mL && (bRm & mR) == mR
                            ok = false; break
                        end
                    end
                    if ok
                        has_global = true; global_max = cand
                    end
                end
            end
        end
    end

    req(has_global && global_max == claimed_B, "exact probe max mismatch: got $(global_max) vs claimed $(claimed_B)")
    return global_max, length(tris)
end

# =============================================================================
# 5. Full Certificate Verifier
# =============================================================================
function verify_cert(cert::Dict{String, Any}; quiet::Bool=false)
    req(String(cert["constant_id"]) == "C_100a" && String(cert["direction"]) == "UB", "bad constant header")
    cb = cert["claimed_bound"]; pr = cert["prior_live_wr"]["bound"]
    p_cl = cb[1]::BigInt; q_cl = cb[2]::BigInt
    p_pr = pr[1]::BigInt; q_pr = pr[2]::BigInt
    req(p_cl > 0 && q_cl > 0 && p_pr > 0 && q_pr > 0, "bad rational bounds")
    req(p_cl * q_pr < p_pr * q_cl, "claimed_bound does not strictly beat prior_live_wr")

    et = cert["exact_totals"]
    K_decl = et["K"]::BigInt; G_decl = et["G"]::BigInt
    A_decl = et["A"]::BigInt; B_decl = et["B"]::BigInt
    T0 = Int(et["T0"]::BigInt)
    B_per_probe = Int128[]
    for x in et["B_per_probe"]
        req(x isa BigInt && abs(x) < (BigInt(1) << 60), "B_per_probe invalid or exceeds 2^60")
        push!(B_per_probe, Int128(x))
    end
    argmax_masks = Int64[]
    for x in et["argmax_masks"]
        req(x isa BigInt && BigInt(0) <= x < (BigInt(1) << 62), "argmax_mask out of range")
        push!(argmax_masks, Int64(x))
    end
    req(sum(BigInt(x) for x in B_per_probe) == B_decl, "B != sum(B_per_probe)")
    req(B_decl >= 0 && G_decl > A_decl && T0 > 0, "B < 0, G <= A, or T0 <= 0")

    # Check exact BigInt quadratic clearing first (fast!)
    a_q = G_decl - A_decl
    b_q = K_decl + A_decl
    clear = a_q * p_cl * p_cl + b_q * p_cl * q_cl - B_decl * q_cl * q_cl
    req(clear > 0, "quadratic clearing failed: (G-A)p^2 + (K+A)pq <= B q^2")

    probes = cert["probes"]
    n_probes = length(probes)
    req(n_probes >= 1 && n_probes == length(B_per_probe) && n_probes == length(argmax_masks), "probe count mismatch")

    # 1. Precompute exact BigInt probe distance matrices & aggregate K and W_map from probes
    probe_dmats = Vector{Matrix{Tuple{BigInt, BigInt}}}(undef, n_probes)
    K_acc = BigInt(0)
    W_map = Dict{Tuple{String, BigInt, BigInt}, BigInt}()
    for pid in 1:n_probes
        P = probes[pid]
        n = Int(P["n"])
        coords_raw = P["coords"]
        req(length(coords_raw) == n, "probe coords length mismatch")
        coords = Vector{NTuple{4, BigInt}}(undef, n)
        for ci_pt in 1:n
            pt = coords_raw[ci_pt]
            req(pt isa Vector && length(pt) == 4 && all(c isa BigInt for c in pt), "bad probe coord tuple")
            coords[ci_pt] = (pt[1]::BigInt, pt[2]::BigInt, pt[3]::BigInt, pt[4]::BigInt)
        end
        req(length(Set(coords)) == n, "duplicate probe coordinates")
        dmat = [dist2_q33(coords[i], coords[j]) for i in 1:n, j in 1:n]
        probe_dmats[pid] = dmat
        for x in P["sing"]; K_acc += (x::BigInt); end
        for pr_e in P["pairs"]
            i = Int(pr_e[1]) + 1; j = Int(pr_e[2]) + 1; w = pr_e[3]::BigInt
            req(1 <= i < j <= n, "bad pair indices")
            d2 = dmat[i, j]
            dk = ("q33", d2[1], d2[2])
            W_map[dk] = get(W_map, dk, BigInt(0)) + w
        end
    end

    # 2. Verify ALL E(2) congruence transfers & cancellation!
    probe_tr_specs = [Tuple{Int128, Vector{Int}, Vector{Tuple{Int, Int128}}}[] for _ in 1:n_probes]
    for tr in cert["transfers"]
        pa = Int(tr["pa"]) + 1; pb = Int(tr["pb"]) + 1
        req(1 <= pa <= n_probes && 1 <= pb <= n_probes, "bad transfer probe id")
        wu_big = tr["w_u"]::BigInt; wv_big = tr["w_v"]::BigInt
        req(wu_big > 0 && wv_big > 0 && wu_big < (BigInt(1) << 60) && wv_big < (BigInt(1) << 60), "bad transfer weight")
        wu = Int128(wu_big); wv = Int128(wv_big)
        u_list = [Int[Int(v) for v in u] for u in tr["u_list"]]
        v_list = [Int[Int(v) for v in v] for v in tr["v_list"]]
        req(!isempty(u_list) && !isempty(v_list), "empty transfer list")
        req(wu_big * BigInt(length(u_list)) == wv_big * BigInt(length(v_list)),
            "transfer cancellation violated: w_u*|u_list| != w_v*|v_list|")
        k = length(u_list[1])
        req(k >= 1 && k <= 20, "bad transfer arity")
        ref_u = u_list[1]
        dmat_a = probe_dmats[pa]; dmat_b = probe_dmats[pb]
        n_a = Int(probes[pa]["n"]); n_b = Int(probes[pb]["n"])
        for u in u_list
            req(length(u) == k && length(Set(u)) == k && all(0 <= vx < n_a for vx in u), "bad u tuple or out-of-range vertex")
            for a in 1:k, b in (a+1):k
                req(dmat_a[u[a] + 1, u[b] + 1] == dmat_a[ref_u[a] + 1, ref_u[b] + 1],
                    "E(2) congruence failure inside u_list")
            end
        end
        for v in v_list
            req(length(v) == k && length(Set(v)) == k && all(0 <= vx < n_b for vx in v), "bad v tuple or out-of-range vertex")
            for a in 1:k, b in (a+1):k
                req(dmat_b[v[a] + 1, v[b] + 1] == dmat_a[ref_u[a] + 1, ref_u[b] + 1],
                    "E(2) congruence failure between u_list and v_list")
            end
        end
        entries = Tuple{Int, Int128}[]
        seen_ep = Set{Int}()
        for e in tr["entries"]
            req(e isa Vector && length(e) == 2 && e[1] isa BigInt && e[2] isa BigInt, "bad transfer entry shape")
            ep = Int(e[1]::BigInt)
            iv_big = e[2]::BigInt
            req(0 <= ep < (1 << k), "transfer entry pattern out of range")
            req(!(ep in seen_ep), "duplicate transfer pattern ep=$(ep) forbidden")
            req(abs(iv_big) < (BigInt(1) << 60), "transfer entry value exceeds 2^60")
            push!(seen_ep, ep)
            push!(entries, (ep, Int128(iv_big)))
        end
        for u in u_list; push!(probe_tr_specs[pa], (wu, u, entries)); end
        for v in v_list; push!(probe_tr_specs[pb], (-wv, v, entries)); end
    end

    # 3. Verify ALL auxiliary hypermetrics (exhaustive 2^m sign proof + exact aggregation!)
    for aq in cert["aux_ineqs"]
        kind = String(aq["kind"])
        lam = aq["lam"]::BigInt
        req(lam >= 0, "negative aux hypermetric multiplier")
        b_vec = Int[Int(x) for x in aq["b_vec"]]
        m = length(b_vec)
        req(m <= 16 && all(b in (-1, 1) for b in b_vec) && sum(b_vec) == 1, "invalid hypermetric b_vec")
        m_neg = count(==(-1), b_vec)
        # Exhaustive 2^m verification of S(S-1)/2 == sum_{b_i=-1} x_i + sum_{i<j} b_i b_j x_i x_j >= 0
        for mask in 0:((1 << m) - 1)
            lhs = 0
            for i in 1:m
                if ((mask >> (i - 1)) & 1) == 1
                    if b_vec[i] == -1; lhs += 1; end
                    for j in (i + 1):m
                        if ((mask >> (j - 1)) & 1) == 1
                            lhs += b_vec[i] * b_vec[j]
                        end
                    end
                end
            end
            req(lhs >= 0, "hypermetric inequality violated on binary vector")
        end
        K_acc -= BigInt(m_neg) * lam
        if kind == "grid2d_hm"
            den = aq["den"]::BigInt; req(den > 0, "bad grid2d_hm den")
            pts_raw = aq["pts"]
            req(length(pts_raw) == m, "pts length mismatch")
            pts = Tuple{BigInt, BigInt}[]
            for p in pts_raw
                req(p isa Vector && length(p) == 2 && p[1] isa BigInt && p[2] isa BigInt, "bad grid2d_hm pt")
                push!(pts, (p[1]::BigInt, p[2]::BigInt))
            end
            for i in 1:m, j in (i + 1):m
                dx = pts[i][1] - pts[j][1]; dy = pts[i][2] - pts[j][2]
                dk = sqrt_rat_key_int(dx * dx + dy * dy, den * den)
                W_map[dk] = get(W_map, dk, BigInt(0)) + BigInt(-b_vec[i] * b_vec[j]) * lam
            end
        elseif kind == "tri7_hm"
            req(m == 7, "tri7_hm requires m == 7")
            r1 = aq["r1"]::BigInt; r2 = aq["r2"]::BigInt; den = aq["den"]::BigInt
            req(r1 > 0 && r2 > 0 && r1 != r2 && den > 0, "bad tri7_hm radii")
            for i in 0:6, j in (i + 1):6
                if i == 0; num = j <= 3 ? r1 * r1 : r2 * r2
                elseif j <= 3; num = BigInt(3) * r1 * r1
                elseif i >= 4; num = BigInt(3) * r2 * r2
                else; num = (j - 3 == i) ? (r2 - r1)^2 : (r1*r1 + r2*r2 + r1*r2); end
                dk = sqrt_rat_key_int(num, den * den)
                W_map[dk] = get(W_map, dk, BigInt(0)) + BigInt(-b_vec[i + 1] * b_vec[j + 1]) * lam
            end
        else
            throw(VerifError("unknown aux kind: " * kind))
        end
    end

    req(K_acc == K_decl, "aggregated K mismatch")
    b_radii_raw = cert["bessel_radii"]; b_weights_raw = cert["bessel_weights"]
    req(length(b_radii_raw) == length(b_weights_raw), "bessel arrays length mismatch")
    W_decl = Dict{Tuple{String, BigInt, BigInt}, BigInt}()
    G_acc = BigInt(0)
    radii_keys = Tuple{String, BigInt, BigInt}[]
    weights_vec = BigInt[]
    for (rk, wv) in zip(b_radii_raw, b_weights_raw)
        req(rk isa Vector && length(rk) == 3 && rk[2] isa BigInt && rk[3] isa BigInt, "bad bessel radius tuple")
        dk = (String(rk[1]), rk[2]::BigInt, rk[3]::BigInt)
        w = wv::BigInt
        req(!haskey(W_decl, dk), "duplicate bessel radius")
        W_decl[dk] = w
        G_acc += w
        push!(radii_keys, dk); push!(weights_vec, w)
    end
    req(G_acc == G_decl, "aggregated G mismatch")
    for (dk, w) in W_map
        if w != 0
            req(get(W_decl, dk, BigInt(0)) == w, "W_map vs bessel_weights mismatch")
        end
    end
    for (dk, w) in W_decl
        req(get(W_map, dk, BigInt(0)) == w, "extra bessel_weight mismatch")
    end

    # 4. Rigorous 256-bit MPFR Bessel J_0 spectral floor on ALL of [0, inf)!
    sqrt33 = bi_sqrt(bi_int(33))
    r_bis = BI[radius_to_bi(dk, sqrt33) for dk in radii_keys]
    tail_sum = bi_int(0)
    s_tail_unit = bi_int(0)
    M_bi = bi_int(0)
    s32_bi = bi_int(0)
    s1_bi = bi_int(0)
    sq2pi = bi_sqrt(TWO_OVER_PI_BI)
    for (r, w) in zip(r_bis, weights_vec)
        aw = abs(w)
        r_inv_sqrt = bi_inv_pos(bi_sqrt(r))
        s_tail_unit = bi_add(s_tail_unit, bi_scale(r_inv_sqrt, aw))
        tail_sum = bi_add(tail_sum, bi_scale(bi_inv_pos(bi_sqrt(bi_scale(r, T0))), aw))
        M_bi = bi_add(M_bi, bi_scale(bi_sq(r), aw))
        s32_bi = bi_add(s32_bi, bi_scale(bi_mul(bi_mul(r, bi_sqrt(r)), sq2pi), aw))
        s1_bi = bi_add(s1_bi, bi_scale(bi_mul(r, TWO_OVER_PI_BI), aw))
    end
    tail_lo = -tail_sum.hi
    A_up = bf_up(A_decl)
    req(tail_lo > A_up, "analytic Bessel tail on [T0, inf) failed to clear A")
    # Also find exact Nicholson cutoff T_nich <= T0 where -sqrt(2/(pi*T_nich)) * sum(|W_r|/sqrt(r)) > A
    T_nich = T0
    for tc in 100:T0
        bnd = bi_mul(bi_sqrt(bi_div_pos_int(TWO_OVER_PI_BI, tc)), s_tail_unit).hi
        if -bnd > A_up
            T_nich = tc
            break
        end
    end
    M_hi = setrounding(BigFloat, RoundUp) do; M_bi.hi / bf_dn(2); end
    R32_hi = s32_bi.hi
    R1_hi = s1_bi.hi

    function local_M_hi(a_num::BigInt, sh::Int)::BigFloat
        if a_num == 0; return M_hi; end
        a_iv = bi_rat(a_num, BigInt(1) << sh)
        inv_a = bi_inv_pos(a_iv)
        inv_sqa = bi_sqrt(inv_a)
        mloc = setrounding(BigFloat, RoundUp) do; R32_hi * inv_sqa.hi + R1_hi * inv_a.hi; end
        return min(M_hi, mloc)
    end

    # Secant cover on [0, T_nich] with canonical dyadic endpoint cache
    cache = Dict{Tuple{BigInt, Int}, BigFloat}()
    function eval_H_lo(num::BigInt, sh::Int)::BigFloat
        while num != 0 && iseven(num) && sh > 0
            num >>= 1; sh -= 1
        end
        key = (num, sh)
        if haskey(cache, key); return cache[key]; end
        t_iv = bi_rat(num, BigInt(1) << sh)
        s_lo = bf_dn(0); s_hi = bf_up(0)
        for (r, w) in zip(r_bis, weights_vec)
            jv = j0_bi(bi_mul(t_iv, r))
            t_prod = bi_scale(jv, w)
            s_lo = setrounding(BigFloat, RoundDown) do; s_lo + t_prod.lo; end
            s_hi = setrounding(BigFloat, RoundUp) do; s_hi + t_prod.hi; end
        end
        req(s_hi > A_up, "spectral floor violated at endpoint $(num)/2^$(sh)")
        cache[key] = s_lo
        return s_lo
    end

    n_secant = 0; max_dep = 0
    for k in 0:(T_nich - 1)
        stk = Tuple{BigInt, BigInt, Int}[(BigInt(k), BigInt(k + 1), 0)]
        while !isempty(stk)
            an, bn, sh = pop!(stk)
            ha = eval_H_lo(an, sh)
            hb = eval_H_lo(bn, sh)
            h_min = min(ha, hb)
            mloc = local_M_hi(an, sh)
            den_pen = BigInt(8) << (2 * sh)
            pen = setrounding(BigFloat, RoundUp) do; mloc / bf_dn(den_pen); end
            lb = setrounding(BigFloat, RoundDown) do; h_min - pen; end
            if lb > A_up
                n_secant += 1
                if sh > max_dep; max_dep = sh; end
            else
                req(sh < 24, "secant cover failed to resolve interval [$(an), $(bn)] / 2^$(sh)")
                an2 = an << 1; bn2 = bn << 1; mn2 = an2 + BigInt(1)
                push!(stk, (mn2, bn2, sh + 1))
                push!(stk, (an2, mn2, sh + 1))
            end
        end
    end

    # 5. Exact exhaustive Int64 probe maxima B_p across ALL 3 probes (order: fastest first so NC2 fails fast!)
    tot_tris = 0
    for pid in n_probes:-1:1
        _, nt = verify_probe_exact(probes[pid], probe_tr_specs[pid], B_per_probe[pid], argmax_masks[pid])
        tot_tris += nt
    end

    if !quiet
        println("PASS C_100a UB Engine 2 (Julia Int128/BigInt + 256-bit MPFR): bound <= $(p_cl)/$(q_cl) < $(p_pr)/$(q_pr)")
        println("  exact totals: K=$(K_decl), G=$(G_decl), A=$(A_decl), B=$(B_decl), B_per_probe=$(B_per_probe), unit_tris=$(tot_tris)")
        println("  clearing margin = $(clear) > 0, secant_intervals=$(n_secant) (max_depth=$(max_dep)), unique_evals=$(length(cache)), T0=$(T0)")
    end
    return true
end

function run_controls(base::Dict{String, Any})
    ncs = Tuple{String, Dict{String, Any}}[]
    c1 = deepcopy(base); c1["claimed_bound"][1] -= BigInt(10000); push!(ncs, ("NC1_overclaimed_bound", c1))
    c2 = deepcopy(base); c2["exact_totals"]["B_per_probe"][3] -= BigInt(1); c2["exact_totals"]["B"] -= BigInt(1); push!(ncs, ("NC2_tampered_probe_B", c2))
    c3 = deepcopy(base); c3["exact_totals"]["A"] = base["exact_totals"]["G"] - BigInt(1); push!(ncs, ("NC3_tampered_A_floor", c3))
    c4 = deepcopy(base); u0 = c4["transfers"][1]["u_list"][1]; u0[1], u0[2] = u0[2], u0[1]; push!(ncs, ("NC4_tampered_congruence", c4))
    c5 = deepcopy(base); c5["transfers"][1]["w_u"] = BigInt(2); push!(ncs, ("NC5_tampered_cancellation", c5))
    c6 = deepcopy(base); c6["aux_ineqs"][1]["lam"] = -c6["aux_ineqs"][1]["lam"]; push!(ncs, ("NC6_negative_aux_lam", c6))
    c7 = deepcopy(base); push!(c7["transfers"][1]["entries"], deepcopy(c7["transfers"][1]["entries"][1])); push!(ncs, ("NC7_duplicate_ep_overflow", c7))
    c8 = deepcopy(base); push!(c8["transfers"], Dict{String, Any}("pa" => BigInt(2), "pb" => BigInt(0), "w_u" => BigInt(1), "w_v" => BigInt(1), "u_list" => Any[Any[BigInt(999)]], "v_list" => Any[Any[BigInt(0)]], "entries" => Any[Any[BigInt(1), BigInt(100)]])); push!(ncs, ("NC8_oob_k1_vertex_999", c8))
    c9 = deepcopy(base); c9["probes"][1]["coords"][1][1] -= (BigInt(1) << 63); push!(ncs, ("NC9_bigint_coord_teleport", c9))
    c10 = deepcopy(base)
    push!(c10["aux_ineqs"], Dict{String, Any}(
        "kind" => "grid2d_hm",
        "name" => "forged_nonEuclidean_wrap",
        "lam" => BigInt(1),
        "b_vec" => Any[BigInt(1), BigInt(1), BigInt(-1)],
        "den" => BigInt(1),
        "pts" => Any[Any[BigInt(0), BigInt(0)], Any[BigInt(1), BigInt(0)], Any[BigInt(-499999), BigInt(1033555020275443112)]],
    ))
    c10["exact_totals"]["K"] -= BigInt(1)
    push!(c10["bessel_radii"], Any["rat", BigInt(1000), BigInt(1)])
    push!(c10["bessel_weights"], BigInt(1))
    c10["exact_totals"]["G"] += BigInt(1)
    push!(ncs, ("NC10_bigint_grid2d_nonEuclidean", c10))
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
    cert_path = joinpath(@__DIR__, "c100a_ub_cert.json")
    cert = json_parse_strict(read(cert_path, String))
    verify_cert(cert; quiet=false)
    nc_ok, nc_tot = run_controls(cert)
    ms = div(time_ns() - t0, 1000000)
    println("ENGINE2_SUMMARY: PASS=true, negative_controls=$(nc_ok)/$(nc_tot), elapsed_ms=$(ms)")
end

main()
