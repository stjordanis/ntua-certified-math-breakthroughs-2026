#!/usr/bin/env julia
#=
Disjoint Engine 2 (Julia 1.12 exact BigInt / Rational{BigInt}) Verifier for C_103a Lower Bound:
  H = 185 (186 positions) -> alpha_0 = 11115 -> C_103a >= 1/5558 (beats live [Gup26H] 1/5618 by 60 denom units!).

Zero floating-point arithmetic anywhere. Zero external package dependencies (Julia Base only).
Independently parses design_186pos_H185.json, builds F_{r^3} via BigInt polynomial arithmetic,
verifies Facts F1-F5, exhausts ALL 125^3 = 1,953,125 ordered triples in F_{125}, checks F_{343},
F_{1331}, F_{2197}, verifies exact Rational{BigInt} scale arithmetic, and checks hostile negative controls.
=#

function check(cond::Bool, msg::String)
    if !cond
        error("VERIFICATION FAILED: " * msg)
    end
end

# Minimal zero-dependency JSON parser for this structured certificate (numbers, strings, bools, arrays, objects)
struct JParser
    s::String
    n::Int
end

function skip_ws(p::JParser, i::Int)
    while i <= p.n && (p.s[i] == ' ' || p.s[i] == '\n' || p.s[i] == '\r' || p.s[i] == '\t')
        i = nextind(p.s, i)
    end
    return i
end

function parse_val(p::JParser, i::Int)
    i = skip_ws(p, i)
    c = p.s[i]
    if c == '{'
        d = Dict{String, Any}()
        i = skip_ws(p, nextind(p.s, i))
        if p.s[i] == '}'
            return d, nextind(p.s, i)
        end
        while true
            k, i = parse_str(p, i)
            i = skip_ws(p, i)
            check(p.s[i] == ':', "Expected ':'")
            v, i = parse_val(p, nextind(p.s, i))
            d[k] = v
            i = skip_ws(p, i)
            if p.s[i] == '}'
                return d, nextind(p.s, i)
            end
            check(p.s[i] == ',', "Expected ','")
            i = skip_ws(p, nextind(p.s, i))
        end
    elseif c == '['
        arr = Any[]
        i = skip_ws(p, nextind(p.s, i))
        if p.s[i] == ']'
            return arr, nextind(p.s, i)
        end
        while true
            v, i = parse_val(p, i)
            push!(arr, v)
            i = skip_ws(p, i)
            if p.s[i] == ']'
                return arr, nextind(p.s, i)
            end
            check(p.s[i] == ',', "Expected ','")
            i = skip_ws(p, nextind(p.s, i))
        end
    elseif c == '"'
        return parse_str(p, i)
    elseif startswith(SubString(p.s, i), "true")
        return true, i + 4
    elseif startswith(SubString(p.s, i), "false")
        return false, i + 5
    else
        # Integer only!
        j = i
        if p.s[j] == '-'
            j = nextind(p.s, j)
        end
        while j <= p.n && isdigit(p.s[j])
            j = nextind(p.s, j)
        end
        return parse(BigInt, SubString(p.s, i, prevind(p.s, j))), j
    end
end

function parse_str(p::JParser, i::Int)
    check(p.s[i] == '"', "Expected '\"'")
    i = nextind(p.s, i)
    buf = IOBuffer()
    while p.s[i] != '"'
        if p.s[i] == '\\'
            i = nextind(p.s, i)
        end
        write(buf, p.s[i])
        i = nextind(p.s, i)
    end
    return String(take!(buf)), nextind(p.s, i)
end

struct CubicF
    r::Int
    a0::Int
    a1::Int
    a2::Int
    theta_pows::Vector{NTuple{3, Int}}
    tr_basis::NTuple{3, Int}
    th_r::NTuple{3, Int}
    th_2r::NTuple{3, Int}
end

function cf_mul(r::Int, a0::Int, a1::Int, a2::Int, x::NTuple{3, Int}, y::NTuple{3, Int})::NTuple{3, Int}
    c0 = x[1] * y[1]
    c1 = x[1] * y[2] + x[2] * y[1]
    c2 = x[1] * y[3] + x[2] * y[2] + x[3] * y[1]
    c3 = x[2] * y[3] + x[3] * y[2]
    c4 = x[3] * y[3]
    c3 -= c4 * a2; c2 -= c4 * a1; c1 -= c4 * a0
    c2 -= c3 * a2; c1 -= c3 * a1; c0 -= c3 * a0
    return (mod(c0, r), mod(c1, r), mod(c2, r))
end

function make_cubic_field(r::Int, a0::Int, a1::Int, a2::Int)
    a0 = mod(a0, r); a1 = mod(a1, r); a2 = mod(a2, r)
    for u in 0:(r - 1)
        check(mod(u^3 + a2 * u^2 + a1 * u + a0, r) != 0, "Cubic reducible mod $r")
    end
    tp = NTuple{3, Int}[(1, 0, 0)]
    for _ in 1:4
        push!(tp, cf_mul(r, a0, a1, a2, tp[end], (0, 1, 0)))
    end
    tb = Int[0, 0, 0]
    for k in 1:3
        ek = (k == 1 ? 1 : 0, k == 2 ? 1 : 0, k == 3 ? 1 : 0)
        s = 0
        for j in 1:3
            ej = (j == 1 ? 1 : 0, j == 2 ? 1 : 0, j == 3 ? 1 : 0)
            s = mod(s + cf_mul(r, a0, a1, a2, ek, ej)[j], r)
        end
        tb[k] = s
    end
    # theta^r
    res = (1, 0, 0); base = (0, 1, 0); e = r
    while e > 0
        if (e & 1) == 1
            res = cf_mul(r, a0, a1, a2, res, base)
        end
        base = cf_mul(r, a0, a1, a2, base, base)
        e >>= 1
    end
    th_r = res
    th_2r = cf_mul(r, a0, a1, a2, th_r, th_r)
    return CubicF(r, a0, a1, a2, tp, (tb[1], tb[2], tb[3]), th_r, th_2r)
end

@inline cf_add(F::CubicF, x::NTuple{3,Int}, y::NTuple{3,Int}) = (mod(x[1]+y[1], F.r), mod(x[2]+y[2], F.r), mod(x[3]+y[3], F.r))
@inline cf_sub(F::CubicF, x::NTuple{3,Int}, y::NTuple{3,Int}) = (mod(x[1]-y[1], F.r), mod(x[2]-y[2], F.r), mod(x[3]-y[3], F.r))
@inline cf_mul(F::CubicF, x::NTuple{3,Int}, y::NTuple{3,Int}) = cf_mul(F.r, F.a0, F.a1, F.a2, x, y)
@inline cf_scale(F::CubicF, k::Int, x::NTuple{3,Int}) = (mod(k*x[1], F.r), mod(k*x[2], F.r), mod(k*x[3], F.r))
@inline cf_frob(F::CubicF, x::NTuple{3,Int}) = (
    mod(x[1] + x[2]*F.th_r[1] + x[3]*F.th_2r[1], F.r),
    mod(x[2]*F.th_r[2] + x[3]*F.th_2r[2], F.r),
    mod(x[2]*F.th_r[3] + x[3]*F.th_2r[3], F.r),
)
@inline cf_trace(F::CubicF, x::NTuple{3,Int}) = mod(x[1]*F.tr_basis[1] + x[2]*F.tr_basis[2] + x[3]*F.tr_basis[3], F.r)
function cf_norm(F::CubicF, x::NTuple{3,Int})::Int
    x1 = cf_frob(F, x); x2 = cf_frob(F, x1)
    p = cf_mul(F, cf_mul(F, x, x1), x2)
    check(p[2] == 0 && p[3] == 0, "Norm not in F_r")
    return p[1]
end

function verify_cert(cert::Dict{String, Any}; full_125::Bool=true, label::String="H185")
    rec = cert["new_certified_record"]
    H = Int(rec["H"])
    P_pos = Int(rec["positions"])
    C_exp = BigInt(rec["determinant_constant"])
    check(P_pos == H + 1, "$label: positions != H+1")
    check(C_exp != 0, "$label: zero C_exp")
    rem_c = abs(C_exp)
    while rem_c % 2 == 0; rem_c ÷= 2; end
    while rem_c % 3 == 0; rem_c ÷= 3; end
    check(rem_c == 1, "$label: C_exp=$C_exp has prime factor >= 5")

    st = cert["strides"]
    S_c = Int(st["coord_stride"]); S_1 = Int(st["digit1_stride"]); S_2 = Int(st["digit2_stride"])
    tg = cert["target_levels"]
    T_c = Int(tg["coord_target"]); T_1 = Int(tg["digit1_target"]); T_2 = Int(tg["digit2_target"])

    rows = cert["rows"]
    check(length(rows) == 3, "$label: must have 3 rows")
    rmap = Dict{Int, Dict{String, Any}}(Int(rw["row_index"]) => rw for rw in rows)
    r1, r2, r3 = rmap[1], rmap[2], rmap[3]

    # Build BigInt Q_tab[row][pos+1, exp+1]
    Q_tab = Vector{Matrix{BigInt}}(undef, 3)
    for (idx, rw) in ((1, r1), (2, r2), (3, r3))
        mp = maximum(Int(o["pos"]) for o in rw["options"])
        M = zeros(BigInt, mp + 1, 3)
        for o in rw["options"]
            M[Int(o["pos"]) + 1, Int(o["exp"]) + 1] += BigInt(o["weight"])
        end
        Q_tab[idx] = M
    end

    # F1 + scalar vanishing
    true_d = Int[0, 0, 0]
    min_d = Int[10^9, 10^9, 10^9]
    for (idx, rw) in ((1, r1), (2, r2), (3, r3))
        jtop = Int(rw["top_exp"]); sh = Int(rw["shift"]); tw = BigInt(rw["top_weight"])
        M = Q_tab[idx]; nr = size(M, 1)
        for b in 0:(nr - 1), e in 0:(nr - 1)
            nz = Tuple{Int,Int}[]
            for a0 in 0:2, a1 in 0:2
                if M[b+1, a0+1] * M[e+1, a1+1] * tw != 0
                    push!(nz, (a0, a1))
                end
            end
            isempty(nz) && continue
            if rw["kind"] == "coord"
                pure_scalar = all(p -> p[1] == jtop && p[2] == jtop, nz)
                for ic in (pure_scalar ? (0:0) : (0:2))
                    deg = S_c * ic + S_1 * b + S_2 * e + sh
                    true_d[idx] = max(true_d[idx], deg)
                    min_d[idx] = min(min_d[idx], deg)
                end
            else
                for s in 0:4
                    deg = S_c * (4 - s) + S_1 * b + S_2 * e + sh
                    true_d[idx] = max(true_d[idx], deg)
                    min_d[idx] = min(min_d[idx], deg)
                end
            end
        end
        check(0 <= min_d[idx] && true_d[idx] <= H, "$label: F1 violated on Row $idx: [$(min_d[idx]), $(true_d[idx])]")
    end

    # F2 & F3
    check(min_d[2] >= 1, "$label: F2 Row 2 ordinary min deg < 1")
    check(Q_tab[1][1, 1] == 0 && Q_tab[1][1, 2] == 0 && Q_tab[1][1, 3] != 0, "$label: F2 Row 1 pivot")
    piv = Q_tab[1][1, 3]^2 * BigInt(r1["top_weight"])
    rem_p = abs(piv)
    while rem_p % 2 == 0; rem_p ÷= 2; end
    while rem_p % 3 == 0; rem_p ÷= 3; end
    check(rem_p == 1, "$label: F2 pivot $piv not unit for r>=5")
    check(true_d[1] + true_d[3] < H, "$label: F3 violated: $(true_d[1]) + $(true_d[3]) >= $H")

    # F4 unique decoding
    tot_sh = Int(r1["shift"]) + Int(r2["shift"]) + Int(r3["shift"])
    act_p = [[p - 1 for p in 1:size(Q_tab[idx], 1) if any(Q_tab[idx][p, :] .!= 0)] for idx in 1:3]
    Bset = sort(unique([b1 + b2 + b3 for b1 in act_p[1] for b2 in act_p[2] for b3 in act_p[3]]))
    hits = Tuple{Int,Int,Int}[]
    for cs in 0:8, B in Bset, E in Bset
        if S_c * cs + S_1 * B + S_2 * E + tot_sh == H
            push!(hits, (cs, B, E))
        end
    end
    check(hits == [(T_c, T_1, T_2)], "$label: F4 decoding failed: $hits")

    # F5 exact BigInt 1D tensor check
    eps = zeros(BigInt, 3, 3, 3)
    for a in 0:2, b in 0:2, c in 0:2
        if a != b && a != c && b != c
            inv = (a > b) + (a > c) + (b > c)
            eps[a+1, b+1, c+1] = (inv % 2 == 0) ? BigInt(1) : BigInt(-1)
        end
    end
    function check_1d(tt::Int)
        T = zeros(BigInt, 3, 3, 3)
        for i in 0:(size(Q_tab[1], 1)-1), j in 0:(size(Q_tab[2], 1)-1)
            l = tt - i - j
            if 0 <= l < size(Q_tab[3], 1)
                for a in 1:3, b in 1:3, c in 1:3
                    T[a, b, c] += Q_tab[1][i+1, a] * Q_tab[2][j+1, b] * Q_tab[3][l+1, c]
                end
            end
        end
        c1d = T[1, 2, 3]
        check(c1d != 0 && T == c1d .* eps, "$label: F5 1D tensor mismatch for t=$tt")
        return c1d
    end
    cd1 = check_1d(T_1)
    cd2 = check_1d(T_2)
    te = (Int(r1["top_exp"]), Int(r2["top_exp"]), Int(r3["top_exp"]))
    check(sort(collect(te)) == [0, 1, 2], "$label: top_exp not perm")
    sgn_t = (((te[1] > te[2]) + (te[1] > te[3]) + (te[2] > te[3])) % 2 == 0) ? BigInt(1) : BigInt(-1)
    wt = BigInt(r1["top_weight"]) * BigInt(r2["top_weight"]) * BigInt(r3["top_weight"])
    C_sym = BigInt(3) * cd1 * cd2 * sgn_t * wt
    check(C_sym == C_exp, "$label: F5 C_sym=$C_sym != $C_exp")

    # Build row polynomials over F_{r^3}
    function build_col(F::CubicF, x::NTuple{3,Int})
        r = F.r
        xr = cf_frob(F, x); xr2 = cf_frob(F, xr)
        p0 = ((1, 0, 0), x, cf_mul(F, x, x))
        p1 = ((1, 0, 0), xr, cf_mul(F, xr, xr))
        p2 = ((1, 0, 0), xr2, cf_mul(F, xr2, xr2))
        polys = [zeros(Int, H + 1) for _ in 1:3]
        for (idx, rw) in ((1, r1), (2, r2), (3, r3))
            M = Q_tab[idx]; nr = size(M, 1)
            sh = Int(rw["shift"]); tw = mod(Int(rw["top_weight"]), r)
            ztop = cf_scale(F, tw, p2[Int(rw["top_exp"]) + 1])
            v1 = Vector{NTuple{3,Int}}(undef, nr)
            v2 = Vector{NTuple{3,Int}}(undef, nr)
            for p_i in 1:nr
                a1 = (0, 0, 0); a2 = (0, 0, 0)
                for ee in 1:3
                    w = mod(Int(M[p_i, ee]), r)
                    if w != 0
                        a1 = cf_add(F, a1, cf_scale(F, w, p0[ee]))
                        a2 = cf_add(F, a2, cf_scale(F, w, p1[ee]))
                    end
                end
                v1[p_i] = a1; v2[p_i] = a2
            end
            poly = polys[idx]
            for b in 0:(nr-1)
                vb = v1[b+1]; vb == (0,0,0) && continue
                for e in 0:(nr-1)
                    ve = v2[e+1]; ve == (0,0,0) && continue
                    Z = cf_mul(F, cf_mul(F, vb, ve), ztop)
                    if rw["kind"] == "coord"
                        for ic in 0:2
                            val = Z[ic+1]
                            if val != 0
                                deg = S_c * ic + S_1 * b + S_2 * e + sh
                                check(0 <= deg <= H, "$label: runtime deg $deg > $H")
                                poly[deg+1] = mod(poly[deg+1] + val, r)
                            end
                        end
                    else
                        for s in 0:4
                            val = cf_trace(F, cf_mul(F, F.theta_pows[s+1], Z))
                            if val != 0
                                deg = S_c * (4 - s) + S_1 * b + S_2 * e + sh
                                check(0 <= deg <= H, "$label: runtime deg $deg > $H")
                                poly[deg+1] = mod(poly[deg+1] + val, r)
                            end
                        end
                    end
                end
            end
            if rw["control_term"] == true
                nx = cf_norm(F, x)
                poly[1] = mod(poly[1] + x[1] * nx * nx, r)
            end
        end
        return polys
    end

    if full_125
        F = make_cubic_field(5, 2, 3, 0)
        elems = [(a, b, c) for a in 0:4 for b in 0:4 for c in 0:4]
        N = length(elems)
        cols = [build_col(F, x) for x in elems]
        # Exact F2 rank implication on all 124^2 = 15,376 nonzero pairs
        for i in 2:N, j in 2:N
            m12 = mod(cols[i][1][1] * cols[j][2][1] - cols[i][2][1] * cols[j][1][1], 5)
            check((m12 == 0) == (elems[i][1] == elems[j][1]), "$label: F2 rank failed")
        end
        # Exhaustive ALL 125^3 = 1,953,125 ordered triples in Julia (exact integer arithmetic)!
        diff_n = [cf_norm(F, cf_sub(F, elems[b], elems[a])) for a in 1:N, b in 1:N]
        # Precompute P_mat[a, b, c] for a < b
        R1_mat = zeros(Int, H + 1, N)
        for y in 1:N, j in 1:(H+1); R1_mat[j, y] = cols[y][2][j]; end
        nz0 = [[(i, cols[u][1][i]) for i in 1:(H+1) if cols[u][1][i] != 0] for u in 1:N]
        nz2 = [[(k, cols[u][3][k]) for k in 1:(H+1) if cols[u][3][k] != 0] for u in 1:N]
        P_arr = zeros(Int, N, N, N)
        D_buf = zeros(Int, H + 1)
        for a in 1:N, b in (a+1):N
            fill!(D_buf, 0)
            for (i, va) in nz0[a], (k, vb) in nz2[b]
                j = H + 2 - i - k # (i-1)+(k-1)+(j-1) = H => j = H+3-i-k! WAIT CHECK:
                # 0-based: i0 + k0 + j0 = H => (i-1)+(k-1)+(j-1)=H => j = H + 3 - i - k!
                j = H + 3 - i - k
                if 1 <= j <= H + 1; D_buf[j] += va * vb; end
            end
            for (i, vb) in nz0[b], (k, va) in nz2[a]
                j = H + 3 - i - k
                if 1 <= j <= H + 1; D_buf[j] -= vb * va; end
            end
            for j in 1:(H+1)
                dj = mod(D_buf[j], 5)
                if dj != 0
                    for y in 1:N
                        r1jy = R1_mat[j, y]
                        if r1jy != 0
                            P_arr[a, b, y] += dj * r1jy
                        end
                    end
                end
            end
            for y in 1:N
                v = mod(P_arr[a, b, y], 5)
                P_arr[a, b, y] = v
                P_arr[b, a, y] = mod(-v, 5)
            end
        end
        C_mod = Int(mod(C_exp, 5))
        checked = 0
        for a in 1:N, b in 1:N, c in 1:N
            checked += 1
            det_v = mod(P_arr[a, c, b] - P_arr[b, c, a] - P_arr[a, b, c], 5)
            exp_v = mod(C_mod * diff_n[a, b] * diff_n[a, c] * diff_n[b, c], 5)
            check(det_v == exp_v, "$label: F125^3 mismatch at ($a,$b,$c): $det_v != $exp_v")
        end
        check(checked == 1953125, "$label: count mismatch")
    end

    # Also test F_{343} (r=7) and F_{1331} (r=11) with direct 6-perm cofactor convolution
    function direct_det_H(Rx, Ry, Rz, r::Int)
        function conv3(A, B, C)
            acc = 0
            for i in 1:(H+1)
                va = A[i]; va == 0 && continue
                for k in 1:(H+1)
                    vc = C[k]; vc == 0 && continue
                    j = H + 3 - i - k
                    if 1 <= j <= H + 1
                        vb = B[j]
                        if vb != 0; acc += va * vb * vc; end
                    end
                end
            end
            return mod(acc, r)
        end
        return mod(
            conv3(Rx[1], Ry[2], Rz[3]) - conv3(Rx[1], Rz[2], Ry[3]) -
            conv3(Ry[1], Rx[2], Rz[3]) + conv3(Ry[1], Rz[2], Rx[3]) +
            conv3(Rz[1], Rx[2], Ry[3]) - conv3(Rz[1], Ry[2], Rx[3]), r)
    end
    for (r, a0, a1, a2) in ((7, 2, 0, 0), (11, 4, 1, 0), (13, 2, 0, 0))
        F = make_cubic_field(r, a0, a1, a2)
        C_mod = Int(mod(C_exp, r))
        st_lcg = 987654321
        for _ in 1:100
            pts = NTuple{3,Int}[]
            for _ in 1:3
                cs = Int[]
                for _ in 1:3
                    st_lcg = (1103515245 * st_lcg + 12345) & 0x7fffffff
                    push!(cs, mod(st_lcg, r))
                end
                push!(pts, (cs[1], cs[2], cs[3]))
            end
            x, y, z = pts[1], pts[2], pts[3]
            dv = direct_det_H(build_col(F, x), build_col(F, y), build_col(F, z), r)
            vel = cf_mul(F, cf_mul(F, cf_sub(F, y, x), cf_sub(F, z, x)), cf_sub(F, z, y))
            ev = mod(C_mod * cf_norm(F, vel), r)
            check(dv == ev, "$label: F_$r^3 mismatch $dv != $ev")
        end
    end

    # Exact Rational{BigInt} scale arithmetic
    alpha0 = BigInt(60) * BigInt(H) + BigInt(15)
    sup_b = BigInt(2) // (alpha0 + BigInt(1))
    prior = BigInt(1) // BigInt(5618)
    check(sup_b == BigInt(1) // BigInt(30 * H + 8), "$label: sup formula")
    if label == "H185"
        check(sup_b > prior, "$label: does not beat 1/5618")
    end
    return (H=H, true_d=true_d, C_sym=C_sym, alpha0=alpha0, sup_b=sup_b)
end

function main()
    cert_path = joinpath(@__DIR__, "design_186pos_H185.json")
    raw = read(cert_path, String)
    cert, _ = parse_val(JParser(raw, lastindex(raw)), 1)
    res = verify_cert(cert; full_125=true, label="H185")
    println("[ENGINE 2 JULIA BigInt PASS] H=$(res.H) max_degs=$(res.true_d) C=$(res.C_sym) alpha0=$(res.alpha0) C_103 >= $(res.sup_b) (beats 1/5618!)")
    println("[ENGINE 2 JULIA BigInt PASS] Exhausted ALL 1,953,125 ordered triples in F_{125}^3 + 300 triples in F_{343}, F_{1331}, F_{2197} (0 mismatches)")

    # Hostile negative controls (3 disjoint mutations)
    bad1 = deepcopy(cert); bad1["new_certified_record"]["H"] = BigInt(184); bad1["new_certified_record"]["positions"] = BigInt(185); bad1["rows"][2]["shift"] = BigInt(5)
    bad2 = deepcopy(cert); push!(bad2["rows"][1]["options"], Dict{String,Any}("exp"=>BigInt(1), "pos"=>BigInt(4), "weight"=>BigInt(1)))
    bad3 = deepcopy(cert); bad3["rows"][2]["options"][1]["weight"] += BigInt(1)
    for (nm, b) in (("NC1_H184_F3", bad1), ("NC2_scalar_vanish_broken", bad2), ("NC3_perturbed_F5", bad3))
        ok_rej = false
        try
            verify_cert(b; full_125=false, label=nm)
        catch e
            ok_rej = true
            println("  [PASS NEGATIVE CONTROL] $nm -> REJECTED")
        end
        check(ok_rej, "Negative control $nm was NOT rejected!")
    end
    println("ENGINE 2 JULIA EXACT VERIFICATION COMPLETE: ALL CHECKS PASSED!")
end

main()
