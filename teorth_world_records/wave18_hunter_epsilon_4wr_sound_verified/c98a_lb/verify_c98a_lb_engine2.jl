#!/usr/bin/env julia
#=
Engine 2 Independent Pure-Stdlib Julia Verifier for C_98a LB (WR #57).
No-Three-in-Line Constant via Two-Patch One-Pass Sweep (P2 in cell (91,91) + P1 in cell (90,90)).

Zero-trust design invariants:
  - Pure Julia stdlib only (`SHA` stdlib for exact SHA-256 authentication).
  - ZERO `@assert`, ZERO `Float64`/`Float32`, ZERO float literals.
  - 100% exact `BigInt` / `Rational{BigInt}` arithmetic throughout!
  - Independently authenticates Kawane v96 SHA-256 & Alswek123 reconstructed SHA-256, Machin pi bound,
    old_sweep, full capacity(h) for P1 u P2, exact P2 & P1 box covers, and exact rational mass > Pre2026c.
  - Runs 6 built-in forged negative controls and confirms 6/6 reject cleanly.
=#

using SHA

# Pinned immutable upstream SHA-256 digests & angular sweep transcripts ([Als2026] / [Kaw2026-98a] / [Pre2026a])
const PINNED_KAWANE_V96_SHA256 = "f1a6d53554df77e30b2fc91056174dcd0058b105259b0fb18fa77b19f2109a8c"
const PINNED_ALSWEK_RECON_SHA256 = "ef71152a939fad489ba86d605464966d45562c4fd32259003a35aa72ca5f962f"
const PINNED_EARLY = Tuple{BigInt, BigInt}[
    (BigInt(2560), BigInt(8422049967282687)),
    (BigInt(5120), BigInt(16844099800291015)),
    (BigInt(10240), BigInt(33688198666096682)),
    (BigInt(16384), BigInt(53901104058291237)),
    (BigInt(16384), BigInt(53901094566748863)),
    (BigInt(16384), BigInt(53881984410588252)),
]
const PINNED_TAIL = Tuple{BigInt, BigInt}[
    (BigInt(2560), BigInt(8422049506752382)),
    (BigInt(5120), BigInt(16844099228711172)),
    (BigInt(10240), BigInt(33688197573709737)),
    (BigInt(16384), BigInt(53900938126127996)),
    (BigInt(16384), BigInt(53872652149808660)),
]

struct VerifError <: Exception
    msg::String
end

@inline function req(cond::Bool, msg::String)
    if !cond
        throw(VerifError(msg))
    end
end

@inline ceil_div(p::BigInt, q::BigInt) = -fld(-p, q)
@inline ceil_div(p::Int128, q::Int128) = -fld(-p, q)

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

function to_rat(pair, nm::String)::Rational{BigInt}
    req(pair isa Vector && length(pair) == 2, nm * ": bad pair")
    a = pair[1]::BigInt; b = pair[2]::BigInt
    req(b > 0, nm * ": non-positive den")
    return a // b
end

function atan_series(q_int::Int, terms::Int)::Rational{BigInt}
    acc = BigInt(0) // BigInt(1)
    qb = BigInt(q_int)
    for i in 0:(terms - 1)
        sgn = iseven(i) ? BigInt(1) : BigInt(-1)
        acc += sgn // (BigInt(2 * i + 1) * qb^(2 * i + 1))
    end
    return acc
end

function square_integral(a::Int128, b::Int128, left::Rational{Int64}, right::Rational{Int64})::BigInt
    p = BigInt(numerator(left)); q = BigInt(denominator(left))
    r = BigInt(numerator(right)); s = BigInt(denominator(right))
    w = r * q - p * s
    e = r * q + p * s
    req(w > 0, "slope order violated")
    ab = BigInt(a); bb = BigInt(b)
    total = ceil_div(ab * ab * w, q * s)
    if bb != 0
        req(p > 0, "singular first interval")
        total += ceil_div(bb * bb * w, p * r)
        cross = BigInt(4) * ab * bb
        w2 = w * w; e2 = e * e
        wp = w; ep = e
        for j in 1:2:11
            total += ceil_div(cross * wp, BigInt(j) * ep)
            wp *= w2; ep *= e2
        end
        if cross > 0
            # wp is now w^13, ep is e^13 -> e^11 * (e^2 - w^2) = (ep / e^2) * (e^2 - w^2)
            total += ceil_div(cross * wp, BigInt(13) * (e^11) * (e2 - w2))
        end
    end
    return total
end

function corners_from_rects(rects::Vector{NTuple{5, Int64}})::Vector{NTuple{3, Int64}}
    out = Dict{Tuple{Int64, Int64}, Int64}()
    for (x0, y0, x1, y1, val) in rects
        if val == 0; continue; end
        out[(x0, y0)] = get(out, (x0, y0), Int64(0)) - val
        out[(x0, y1)] = get(out, (x0, y1), Int64(0)) + val
        out[(x1, y0)] = get(out, (x1, y0), Int64(0)) + val
        out[(x1, y1)] = get(out, (x1, y1), Int64(0)) - val
    end
    res = NTuple{3, Int64}[]
    for ((x, y), c) in out
        if c != 0
            push!(res, (x, y, c))
        end
    end
    return res
end

function chart_eval(table::Vector{NTuple{3, Int64}}, px::Int64, py::Int64, cx::Int64, cy::Int64)::BigInt
    changes = Dict{Rational{Int64}, Tuple{Int128, Int128}}()
    a = Int128(0)
    b = Int128(0)
    for (x, y, c) in table
        X = c > 0 ? px : cx
        Y = c > 0 ? py : cy
        dx = x - X
        dy = Y - y
        req(dy != 0, "horizontal grid line collision")
        da = Int128(c) * Int128(x - px)
        db = Int128(c) * Int128(py - y)
        if dy > 0
            a += da
            b += db
        end
        if Int128(dy) * Int128(dx + dy) < 0
            m = (-dy) // dx
            sgn = dx > 0 ? Int128(1) : Int128(-1)
            prev = get(changes, m, (Int128(0), Int128(0)))
            changes[m] = (prev[1] + sgn * da, prev[2] + sgn * db)
        end
    end
    req(b == 0, "nonzero pole at zero")
    keys_sorted = sort(collect(keys(changes)))
    left = Int64(0) // Int64(1)
    total = BigInt(0)
    for right in keys_sorted
        (da, db) = changes[right]
        total += square_integral(a, b, left, right)
        a += da
        b += db
        left = right
    end
    return total + square_integral(a, b, left, Int64(1) // Int64(1))
end

function risk_pt(tables::NTuple{4, Vector{NTuple{3, Int64}}}, px::Int64, py::Int64, cx::Int64, cy::Int64, nd::Int64, den2::BigInt, pi2::Rational{BigInt})::Rational{BigInt}
    tot = chart_eval(tables[1], px, py, cx, cy) +
          chart_eval(tables[2], py, px, cy, cx) +
          chart_eval(tables[3], px, nd - py, cx, nd - cy) +
          chart_eval(tables[4], py, nd - px, cy, nd - cx)
    return ((BigInt(3) * tot) // den2) / pi2
end

function verify_cert(cert::Dict{String, Any}; quiet::Bool=false)
    gp = cert["grid_params"]
    N = Int(gp["N"]); D_base = Int(gp["D_base"]); D_mul = Int(gp["D_mul"]); U = Int(gp["U"])
    req(N == 96 && D_base == 256 && D_mul == 2 && U == 100000, "unexpected grid_params")
    D = Int64(D_base * D_mul)
    ND = Int64(N) * D

    lam = to_rat(cert["lam"], "lam")
    pi_lo = to_rat(cert["pi_lower"], "pi_lower")
    req(lam > 1, "lam <= 1")
    req(BigInt(16) * atan_series(5, 8) - BigInt(4) * atan_series(239, 3) > pi_lo, "Machin pi bound failed")

    claimed_q = to_rat(cert["claimed_bound"], "claimed_bound")
    prior_q = to_rat(cert["prior_live_wr"]["bound"], "prior_live_wr.bound")
    exact_mass_q = to_rat(cert["exact_mass"], "exact_mass")
    req(claimed_q > prior_q, "claimed does not beat prior WR")

    # 1. Authenticate tables & SHA-256
    h_raw = cert["table_h"]; t_raw = cert["table_t"]
    req(length(h_raw) == N && length(t_raw) == N + 1, "bad table size")
    h = [Int64[Int64(x) for x in row] for row in h_raw]
    t = [Int64[Int64(x) for x in row] for row in t_raw]

    buf = IOBuffer()
    println(buf, N)
    for row in h; println(buf, join(row, " ")); end
    for row in t; println(buf, join(row, " ")); end
    trans = cert["inherited_sweep_transcripts"]
    req(String(trans["kawane_v96_sha256"]) == PINNED_KAWANE_V96_SHA256, "Kawane v96 SHA-256 metadata does not match pinned upstream")
    req(bytes2hex(sha256(take!(buf))) == PINNED_KAWANE_V96_SHA256, "Kawane v96 table SHA-256 mismatch vs pinned upstream")

    h_sum = BigInt(0); h_max = Int64(0)
    for i in 1:N, j in 1:N
        req(h[i][j] == h[j][i], "h asymmetric")
        req(h[i][j] >= 0, "negative h")
        if h[i][j] > h_max; h_max = h[i][j]; end
        h_sum += BigInt(h[i][j])
    end
    req(h_max == 795012 && h_sum == BigInt(1445165795), "h range/mass mismatch")
    req(h[91][91] == 6065 && h[92][92] == 67247, "patch cell heights mismatch")

    for i in 1:(N+1), j in 1:(N+1)
        req(t[i][j] == t[j][i], "t asymmetric")
    end
    for i in 1:N, j in 1:N
        if t[i][j] == t[i+1][j+1]
            req(t[i][j] != t[i+1][j] && t[i][j] != t[i][j+1], "flat clock triangle")
        end
    end

    prev = [copy(row) for row in h]
    for tr in cert["before_changes"]
        ii = Int(tr[1]) + 1; jj = Int(tr[2]) + 1; vv = Int64(tr[3])
        req(1 <= ii <= jj <= N, "bad before_changes")
        prev[ii][jj] = vv; prev[jj][ii] = vv
    end
    pbuf = IOBuffer()
    println(pbuf, N)
    for row in prev; println(pbuf, join(row, " ")); end
    for row in t; println(pbuf, join(row, " ")); end
    req(String(trans["alswek_reconstructed_sha256"]) == PINNED_ALSWEK_RECON_SHA256, "Alswek SHA-256 metadata does not match pinned upstream")
    req(bytes2hex(sha256(take!(pbuf))) == PINNED_ALSWEK_RECON_SHA256, "Alswek reconstructed table SHA-256 mismatch vs pinned upstream")

    n_chg = 0; min_vt = typemax(Int64)
    for i in 1:N, j in 1:N
        if h[i][j] != prev[i][j]
            n_chg += 1
            for a in 0:1, b in 0:1
                if t[i+a][j+b] < min_vt; min_vt = t[i+a][j+b]; end
            end
        end
    end
    req(n_chg == 299 && min_vt == 1901028 && min_vt > 1900000, "early region invariant failed")

    # 2. Pinned upstream old_sweep angular transcripts (never trust unpinned JSON transcripts!)
    early_raw = trans["early"]
    tail_raw = trans["tail"]
    req(early_raw isa Vector && length(early_raw) == length(PINNED_EARLY), "early transcript length mismatch vs pinned upstream")
    req(tail_raw isa Vector && length(tail_raw) == length(PINNED_TAIL), "tail transcript length mismatch vs pinned upstream")
    for (idx, (pb, pv)) in enumerate(PINNED_EARLY)
        pair = early_raw[idx]
        req(pair isa Vector && length(pair) == 2 && pair[1] == pb && pair[2] == pv, "early transcript tampered vs pinned upstream")
    end
    for (idx, (pb, pv)) in enumerate(PINNED_TAIL)
        pair = tail_raw[idx]
        req(pair isa Vector && length(pair) == 2 && pair[1] == pb && pair[2] == pv, "tail transcript tampered vs pinned upstream")
    end
    k_max = BigInt(0) // BigInt(1)
    for (b, v) in vcat(PINNED_EARLY, PINNED_TAIL)
        cand = v // (b * BigInt(10)^12)
        if cand > k_max; k_max = cand; end
    end
    req(BigInt(3) * lam * lam * k_max < (BigInt(1) - BigInt(1) // BigInt(10)^8) * pi_lo * pi_lo, "old_sweep exceeded")

    # 3. Parse P2 & P1 (strictly verify cell coordinates [91, 91] and [90, 90]!)
    p2 = cert["p2_square"]
    p2_cell = p2["cell"]
    req(p2_cell isa Vector && length(p2_cell) == 2 && p2_cell[1] == BigInt(91) && p2_cell[2] == BigInt(91), "p2_square.cell must be [91, 91]")
    a2 = Int(p2["a2"]); b2 = Int(p2["b2"]); dh91_int = Int64(p2["dh91_int"])
    thresh2 = to_rat(p2["risk_threshold"], "p2.risk_threshold")
    B2 = Int64[Int64(x) for x in p2["strip_ceilings_1e6"]]
    req(0 < a2 < b2 < D_base && iseven(b2 - a2) && thresh2 < 1 && length(B2) == div(b2 - a2, 2), "bad P2")

    p1 = cert["p1_rotated_rect"]
    p1_cell = p1["cell"]
    req(p1_cell isa Vector && length(p1_cell) == 2 && p1_cell[1] == BigInt(90) && p1_cell[2] == BigInt(90), "p1_rotated_rect.cell must be [90, 90]")
    u0 = Int(p1["u0"]); u1 = Int(p1["u1"]); v0 = Int(p1["v0"])
    v_slices = [(Int(s[1]), Int(s[2])) for s in p1["v_slices"]]
    thresh1 = to_rat(p1["risk_threshold"], "p1.risk_threshold")
    B1 = Int64[Int64(x) for x in p1["strip_ceilings_1e6"]]
    req(0 < u0 < u1 < D_base && iseven(u1 - u0) && v0 > 0 && u0 - v0 > 0 && u1 + v0 < D_base, "bad P1")
    req(thresh1 < 1 && length(B1) == div(u1 - u0, 2), "bad B1 or thresh1")
    cur_v = 0
    for (vL, vR) in v_slices
        req(vL == cur_v && vR > vL, "bad v_slices"); cur_v = vR
    end
    req(cur_v == v0, "v_slices incomplete")

    h90 = BigInt(h[91][91]) // BigInt(U)
    h91 = BigInt(h[92][92]) // BigInt(U)
    d90 = BigInt(1) - lam * h90
    d91 = BigInt(1) - lam * h91
    req(d90 > 0 && d91 > 0 && BigInt(dh91_int) >= d91 * BigInt(U) / lam, "dh91_int majorant failed")

    au2 = BigInt((b2 - a2)^2)
    au1 = BigInt(2 * (u1 - u0) * (2 * v0))
    area2 = au2 // BigInt((N * D_base)^2)
    area1 = au1 // BigInt((N * D_base)^2)
    mass = lam * (h_sum // BigInt(N * N * U)) + d91 * area2 + d90 * area1
    req(mass == exact_mass_q && claimed_q < mass && claimed_q > prior_q, "exact mass check failed")

    # 4. Capacity
    function line_load(a::Int, b::Int, c::Int)::Rational{BigInt}
        w = abs(a); v = BigInt(0)
        for i in 0:(N * w - 1)
            j = fld(a * (2 * i + 1) + 2 * w * c, 2 * w * b)
            if 0 <= j < N
                v += BigInt(h[div(i, w) + 1][j + 1])
            end
        end
        return v // BigInt(N * U * w * b)
    end
    caps = Dict{Int, Rational{BigInt}}()
    for b in 1:4
        best = BigInt(0) // BigInt(1)
        for a in (-b):b
            if a != 0 && gcd(abs(a), b) == 1
                for c in (-N * max(0, a)):(N * (b - min(0, a)))
                    v = line_load(a, b, c)
                    if v > best; best = v; end
                end
            end
        end
        caps[b] = best
    end
    max_row = maximum(sum(BigInt(x) for x in row) for row in h) // BigInt(N * U)
    if max_row > caps[1]; caps[1] = max_row; end
    caps[5] = BigInt(h_max) // BigInt(5 * U)
    near_list = [sum(BigInt(x) for x in h[91]) // BigInt(N * U), sum(BigInt(x) for x in h[92]) // BigInt(N * U)]
    for c in -1:1; push!(near_list, line_load(1, 1, c)); end
    for c in 180:184; push!(near_list, line_load(-1, 1, c)); end
    near = maximum(near_list)
    extra = d90 * (BigInt((u1 - u0) + 2 * v0) // BigInt(N * D_base)) + d91 * (BigInt(b2 - a2) // BigInt(N * D_base))
    req(lam * caps[1] < 2 && lam * near + extra < 2 && lam * maximum(caps[b] for b in 2:5) + extra < 2, "line load >= 2")

    # 5. Strip inequalities
    pi2 = pi_lo * pi_lo
    for j in 0:(length(B2) - 1)
        x_pos = a2 + 2 * j
        xv = lam * lam * (BigInt(B2[j + 1]) // BigInt(10)^6)
        yv = d91 * d91 * BigInt(6) * area2 * (BigInt(b2 - x_pos) // BigInt(b2 - a2)) / pi2
        gap = thresh2 - xv - yv
        req(gap > 0 && gap * gap > BigInt(4) * xv * yv, "P2 strip risk failed")
    end
    for j in 0:(length(B1) - 1)
        u_pos = u0 + 2 * j
        xv = lam * lam * (BigInt(B1[j + 1]) // BigInt(10)^6)
        yv = d90 * d90 * BigInt(6) * area1 * (BigInt(u1 - u_pos) // BigInt(u1 - u0)) / pi2
        gap = thresh1 - xv - yv
        req(gap > 0 && gap * gap > BigInt(4) * xv * yv, "P1 strip risk failed")
    end

    # 6. Exact box covers
    base_rects = NTuple{5, Int64}[]
    rev_rects = NTuple{5, Int64}[]
    for x in 0:(N - 1), y in 0:(N - 1)
        v = h[x + 1][y + 1]
        if v != 0
            push!(base_rects, (Int64(x)*D, Int64(y)*D, Int64(x+1)*D, Int64(y+1)*D, v))
            push!(rev_rects, (Int64(x)*D, Int64(N-1-y)*D, Int64(x+1)*D, Int64(N-y)*D, v))
        end
    end
    c0 = corners_from_rects(base_rects); r0 = corners_from_rects(rev_rects)
    t0_tbl = (c0, c0, r0, r0)

    dm = Int64(D_mul)
    p2_b = copy(base_rects); push!(p2_b, (Int64(91)*D + dm*a2, Int64(91)*D + dm*a2, Int64(91)*D + dm*b2, Int64(91)*D + dm*b2, dh91_int))
    p2_r = copy(rev_rects); push!(p2_r, (Int64(91)*D + dm*a2, ND - (Int64(91)*D + dm*b2), Int64(91)*D + dm*b2, ND - (Int64(91)*D + dm*a2), dh91_int))
    c1 = corners_from_rects(p2_b); r1 = corners_from_rects(p2_r)
    t1_tbl = (c1, c1, r1, r1)

    den2 = (BigInt(ND) * BigInt(U))^2
    step = Int64(2) * dm
    c91 = Int64(91) * D
    for j in 0:(length(B2) - 1)
        xb = Int64(a2 + 2 * j)
        lim = BigInt(B2[j + 1]) // BigInt(10)^6
        for yb in a2:2:(b2 - 2)
            cx = c91 + dm * xb + dm; cy = c91 + dm * Int64(yb) + dm
            for ix in (Int64(0), step), iy in (Int64(0), step)
                val = risk_pt(t0_tbl, c91 + dm * xb + ix, c91 + dm * Int64(yb) + iy, cx, cy, ND, den2, pi2)
                req(val <= lim, "P2 box cover exceeded B2")
            end
        end
    end

    for j in 0:(length(B1) - 1)
        ub = Int64(u0 + 2 * j)
        u_sc = dm * ub; uc = u_sc + dm
        lim = BigInt(B1[j + 1]) // BigInt(10)^6
        for (vL, vR) in v_slices
            vL_sc = dm * Int64(vL); vR_sc = dm * Int64(vR)
            vc = div(vL_sc + vR_sc, Int64(2))
            cx = c91 - uc - vc; cy = c91 - uc + vc
            for uu in (u_sc, u_sc + step), vv in (vL_sc, vR_sc)
                val = risk_pt(t1_tbl, c91 - uu - vv, c91 - uu + vv, cx, cy, ND, den2, pi2)
                req(val <= lim, "P1 box cover exceeded B1")
            end
        end
    end

    if !quiet
        println("PASS C_98a LB Engine 2 (Julia exact Rational{BigInt}): exact mass = $(numerator(mass))/$(denominator(mass)) > $(numerator(claimed_q))/$(denominator(claimed_q)) > $(numerator(prior_q))/$(denominator(prior_q))")
    end
    return mass
end

function run_controls(base::Dict{String, Any})
    ncs = Tuple{String, Dict{String, Any}}[]
    c1 = deepcopy(base); c1["claimed_bound"][1] += BigInt(10)^7; push!(ncs, ("NC1_overclaimed", c1))
    c2 = deepcopy(base); c2["lam"] = Any[BigInt(1000000740), BigInt(1000000000)]; push!(ncs, ("NC2_excessive_lam", c2))
    c3 = deepcopy(base); c3["table_h"][1][1] += BigInt(1); push!(ncs, ("NC3_tampered_h_sha256", c3))
    c4 = deepcopy(base); c4["p2_square"]["dh91_int"] -= BigInt(10); push!(ncs, ("NC4_underweighted_dh91", c4))
    c5 = deepcopy(base); c5["p2_square"]["strip_ceilings_1e6"][1] -= BigInt(200); push!(ncs, ("NC5_forged_B2_strip0", c5))
    c6 = deepcopy(base); c6["p1_rotated_rect"]["strip_ceilings_1e6"][1] -= BigInt(200); push!(ncs, ("NC6_forged_B1_strip0", c6))
    c7 = deepcopy(base)
    c7["inherited_sweep_transcripts"]["early"] = Any[Any[p[1], div(p[2], BigInt(2))] for p in c7["inherited_sweep_transcripts"]["early"]]
    c7["lam"] = Any[BigInt(1000010000), BigInt(1000000000)]
    push!(ncs, ("NC7_unpinned_transcript_tamper", c7))
    c8 = deepcopy(base)
    c8["table_h"][11][11] += BigInt(1); c8["table_h"][12][12] += BigInt(1)
    c8["table_h"][11][12] -= BigInt(1); c8["table_h"][12][11] -= BigInt(1)
    fbuf = IOBuffer(); println(fbuf, Int(c8["grid_params"]["N"]))
    for row in c8["table_h"]; println(fbuf, join(row, " ")); end
    for row in c8["table_t"]; println(fbuf, join(row, " ")); end
    c8["inherited_sweep_transcripts"]["kawane_v96_sha256"] = bytes2hex(sha256(take!(fbuf)))
    push!(ncs, ("NC8_self_hash_table_h", c8))
    c9 = deepcopy(base); c9["p2_square"]["cell"] = Any[BigInt(10), BigInt(10)]; push!(ncs, ("NC9_wrong_p2_cell", c9))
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
    cert_path = joinpath(@__DIR__, "c98a_lb_cert.json")
    cert = json_parse_strict(read(cert_path, String))
    verify_cert(cert; quiet=false)
    nc_ok, nc_tot = run_controls(cert)
    ms = div(time_ns() - t0, 1000000)
    println("ENGINE2_SUMMARY: PASS=true, negative_controls=$(nc_ok)/$(nc_tot), elapsed_ms=$(ms)")
end

main()
