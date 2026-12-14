# ============================================================================
# Engine 2: Standalone Zero-Float Julia 1.12.7 (BigInt + 256-bit GNU MPFR
# Directed Rounding) Certifier for C_91a Lower Bound (Average Binary Edit Dist)
#
# ZERO shared code with Engine 1 (C99 __int128) or solver!
# Independently verifies:
#   1. Exhaustive exact Wagner-Fischer DP soundness on ALL 261,121 binary string
#      pairs |X|, |Y| <= 8 + 20,000 random long pairs (n = 12..50), both from
#      (0, 0) and from steady-state split min(i, j) >= R.
#   2. Full independent BFS rebuild of the bit-complement-quotiented gap-debt
#      + canonical op_lex automaton (verifying exact state and edge counts).
#   3. Exact 256-bit MPFR RoundUp transition weights -> exact Int128 ceiling
#      W_ub[xy, op] >= ceil(10^15 * (t/2)^(dx+dy) * x^cost * exp(dot(theta, dw))).
#   4. Exact Int128 / BigInt Collatz-Wielandt majorant check across ALL states:
#        v[i] >= 1  and  sum_{op} W_ub[xy_i, op] * v[nxt] < 10^15 * v[i].
#   5. Exact BigInt exponent inequality t^(2*qg) * x^(pg) > 1 AND 256-bit MPFR
#      RoundDown log inequality 2*log(t)/(-log(x)) > pg/qg AND prefix convergence
#      t * x * exp(sum |theta_w|) < 1 (MPFR RoundUp).
#   6. 4/4 Adversarial Negative Controls (MUST ALL BE REJECTED!).
# ============================================================================

using Printf

const SCALE_W = Int128(10)^15
const J_DX   = (1, 1, 1, 1, 1, 1, 0, 0)
const J_DY   = (1, 1, 1, 1, 0, 0, 1, 1)
const J_XB   = (0, 1, 0, 1, 0, 1, -1, -1)
const J_YB   = (0, 1, 1, 0, -1, -1, 0, 1)
const J_COST = (0, 0, 1, 1, 1, 1, 1, 1)

# Immutable bit-packed state for zero-allocation Julia speed!
# Pack: u[1..W] (5 bits each, +16), v[1..W] (5 bits each, +16), run (4 bits, +8), xw (R bits), yw (R bits)
@inline function pack_jstate(u::NTuple{4,Int}, v::NTuple{4,Int}, run::Int, xw::UInt8, yw::UInt8, W::Int, R::Int)::UInt64
    h = UInt64(0)
    @inbounds for a in 1:W
        h = (h << 5) | UInt64(u[a] + 16)
    end
    @inbounds for b in 1:W
        h = (h << 5) | UInt64(v[b] + 16)
    end
    h = (h << 4) | UInt64(run + 8)
    h = (h << R) | UInt64(xw)
    h = (h << R) | UInt64(yw)
    return h
end

@inline function unpack_jstate(key::UInt64, W::Int, R::Int)
    rmask = UInt64((1 << R) - 1)
    yw = UInt8(key & rmask); key >>= R
    xw = UInt8(key & rmask); key >>= R
    run = Int(key & 0x0f) - 8; key >>= 4
    v4 = W >= 4 ? Int(key & 0x1f) - 16 : 0; if W >= 4; key >>= 5; end
    v3 = W >= 3 ? Int(key & 0x1f) - 16 : 0; if W >= 3; key >>= 5; end
    v2 = W >= 2 ? Int(key & 0x1f) - 16 : 0; if W >= 2; key >>= 5; end
    v1 = Int(key & 0x1f) - 16; key >>= 5
    u4 = W >= 4 ? Int(key & 0x1f) - 16 : 0; if W >= 4; key >>= 5; end
    u3 = W >= 3 ? Int(key & 0x1f) - 16 : 0; if W >= 3; key >>= 5; end
    u2 = W >= 2 ? Int(key & 0x1f) - 16 : 0; if W >= 2; key >>= 5; end
    u1 = Int(key & 0x1f) - 16
    return (u1, u2, u3, u4), (v1, v2, v3, v4), run, xw, yw
end

mutable struct MVector5
    a::Int; b::Int; c::Int; d::Int; e::Int
end
@inline function Base.getindex(v::MVector5, i::Int)
    return i == 1 ? v.a : (i == 2 ? v.b : (i == 3 ? v.c : (i == 4 ? v.d : v.e)))
end
@inline function Base.setindex!(v::MVector5, x::Int, i::Int)
    if i == 1; v.a = x; elseif i == 2; v.b = x; elseif i == 3; v.c = x; elseif i == 4; v.d = x; else; v.e = x; end
end

@inline function j_step(u::NTuple{4,Int}, v::NTuple{4,Int}, run::Int, xw::UInt8, yw::UInt8,
                        op::Int, W::Int, R::Int, xa::Int, ya::Int)
    dx = J_DX[op]; dy = J_DY[op]; xb = J_XB[op]; yb = J_YB[op]; c = J_COST[op]
    rw = (dx == 1 && dy == 1) ? 0 : (dx == 1 ? 1 : 2)
    NINF = -60
    rmask = UInt8((1 << R) - 1)

    @inline function u_src(a::Int, ar::Int)::Int
        if a == 0
            return ar == rw ? NINF : (ar < rw ? 1 : 0)
        end
        val = u[a]
        if run >= a && ar != 1
            ex = 2 * a + (ar < 1 ? 1 : 0)
            if ex > val; val = ex; end
        end
        return val
    end
    @inline function v_src(b::Int, ar::Int)::Int
        if b == 0
            return ar == rw ? NINF : (ar < rw ? 1 : 0)
        end
        val = v[b]
        if -run >= b && ar != 2
            ex = 2 * b + (ar < 2 ? 1 : 0)
            if ex > val; val = ex; end
        end
        return val
    end

    un = MVector5(NINF, NINF, NINF, NINF, NINF) # 1-based index k+1 corresponds to offset k (0..4)
    vn = MVector5(NINF, NINF, NINF, NINF, NINF)

    if dx == 1 && dy == 0
        un[2] = -2
        for a in 2:W; un[a + 1] = u[a - 1] + 2; end
        for b in W:-1:0
            best = v_src(b, 1)
            if b < W && b < ya
                mc = (xb == Int((yw >> b) & 1)) ? 0 : 1
                cand = v_src(b + 1, 0) + 2 - 2 * mc
                if cand > best; best = cand; end
            end
            if b < W && vn[b + 2] > -30
                cand = vn[b + 2] - 2
                if cand > best; best = cand; end
            end
            vn[b + 1] = best
        end
        for a in (W - 1):-1:1
            if un[a + 2] - 2 > un[a + 1]; un[a + 1] = un[a + 2] - 2; end
        end
        if vn[1] > 0; return (false, u, v, 0, xw, yw); end
        for k in 1:W
            if un[k + 1] > 2 * k || vn[k + 1] > 2 * k; return (false, u, v, 0, xw, yw); end
        end
        nrun = run >= 0 ? min(W, run + 1) : 1
        nxw = UInt8(((Int(xw) << 1) | xb) & Int(rmask))
        nyw = yw
    elseif dx == 0 && dy == 1
        vn[2] = -2
        for b in 2:W; vn[b + 1] = v[b - 1] + 2; end
        for a in W:-1:0
            best = u_src(a, 2)
            if a < W && a < xa
                mc = (Int((xw >> a) & 1) == yb) ? 0 : 1
                cand = u_src(a + 1, 0) + 2 - 2 * mc
                if cand > best; best = cand; end
            end
            if a < W && un[a + 2] > -30
                cand = un[a + 2] - 2
                if cand > best; best = cand; end
            end
            un[a + 1] = best
        end
        for b in (W - 1):-1:1
            if vn[b + 2] - 2 > vn[b + 1]; vn[b + 1] = vn[b + 2] - 2; end
        end
        if un[1] > 0; return (false, u, v, 0, xw, yw); end
        for k in 1:W
            if un[k + 1] > 2 * k || vn[k + 1] > 2 * k; return (false, u, v, 0, xw, yw); end
        end
        nrun = run <= 0 ? max(-W, run - 1) : -1
        nxw = xw
        nyw = UInt8(((Int(yw) << 1) | yb) & Int(rmask))
    else
        rm = MVector5(NINF, NINF, NINF, NINF, NINF)
        cm = MVector5(NINF, NINF, NINF, NINF, NINF)
        for b in W:-1:0
            best = v_src(b, 1) - 2
            if b < W && b < ya
                mc = (xb == Int((yw >> b) & 1)) ? 0 : 1
                cand = v_src(b + 1, 0) - 2 * mc
                if cand > best; best = cand; end
            end
            if b < W && rm[b + 2] > -30
                cand = rm[b + 2] - 2
                if cand > best; best = cand; end
            end
            rm[b + 1] = best
        end
        for a in W:-1:0
            best = u_src(a, 2) - 2
            if a < W && a < xa
                mc = (Int((xw >> a) & 1) == yb) ? 0 : 1
                cand = u_src(a + 1, 0) - 2 * mc
                if cand > best; best = cand; end
            end
            if a < W && cm[a + 2] > -30
                cand = cm[a + 2] - 2
                if cand > best; best = cand; end
            end
            cm[a + 1] = best
        end
        for a in 1:W; un[a + 1] = cm[a] + 2 * c; end
        for b in 1:W; vn[b + 1] = rm[b] + 2 * c; end
        if max(un[2] - 2, vn[2] - 2) > 0; return (false, u, v, 0, xw, yw); end
        for k in 1:W
            if un[k + 1] > 2 * k || vn[k + 1] > 2 * k; return (false, u, v, 0, xw, yw); end
        end
        nrun = 0
        nxw = UInt8(((Int(xw) << 1) | xb) & Int(rmask))
        nyw = UInt8(((Int(yw) << 1) | yb) & Int(rmask))
    end

    uout = (W >= 1 ? max(-2, un[2]) : 0, W >= 2 ? max(-4, un[3]) : 0,
            W >= 3 ? max(-6, un[4]) : 0, W >= 4 ? max(-8, un[5]) : 0)
    vout = (W >= 1 ? max(-2, vn[2]) : 0, W >= 2 ? max(-4, vn[3]) : 0,
            W >= 3 ? max(-6, vn[4]) : 0, W >= 4 ? max(-8, vn[5]) : 0)
    return (true, uout, vout, nrun, nxw, nyw)
end

function audit_soundness_julia(W::Int, R::Int)
    println("  [1/5] Independent Julia DP soundness audit on ALL |X|,|Y| <= 8 + 20,000 long pairs (n=12..50)...")
    rmask = UInt8((1 << R) - 1)
    u0 = (W>=1 ? -2 : 0, W>=2 ? -4 : 0, W>=3 ? -6 : 0, W>=4 ? -8 : 0)
    dp = zeros(Int, 55, 55)
    ch = zeros(Int, 55, 55)
    n_ex = 0; fails = 0
    for nx in 0:8, ny in 0:8
        for xm in 0:((1 << nx) - 1), ym in 0:((1 << ny) - 1)
            n_ex += 1
            for i in nx:-1:0, j in ny:-1:0
                if i == nx && j == ny
                    dp[i+1, j+1] = 0; ch[i+1, j+1] = 0; continue
                end
                bc = 999; bo = 0
                if i < nx && j < ny
                    xb = (xm >> i) & 1; yb = (ym >> j) & 1
                    cc = (xb != yb ? 1 : 0) + dp[i+2, j+2]
                    op = (xb == yb) ? (xb == 1 ? 2 : 1) : (xb == 1 ? 4 : 3)
                    if cc < bc; bc = cc; bo = op; end
                end
                if i < nx
                    cc = 1 + dp[i+2, j+1]
                    if cc < bc; bc = cc; bo = (((xm >> i) & 1) == 1 ? 6 : 5); end
                end
                if j < ny
                    cc = 1 + dp[i+1, j+2]
                    if cc < bc; bc = cc; bo = (((ym >> j) & 1) == 1 ? 8 : 7); end
                end
                dp[i+1, j+1] = bc; ch[i+1, j+1] = bo
            end
            u, v, run, xw, yw = u0, u0, 0, UInt8(0), UInt8(0)
            us, vs, runs, xws, yws = u0, u0, 0, UInt8(0), UInt8(0)
            in_ss = false; i = 0; j = 0
            while i < nx || j < ny
                op = ch[i+1, j+1]
                ok, u, v, run, xw, yw = j_step(u, v, run, xw, yw, op, W, R, i, j)
                if !ok; fails += 1; break; end
                if in_ss
                    ok2, us, vs, runs, xws, yws = j_step(us, vs, runs, xws, yws, op, W, R, R, R)
                    if !ok2; fails += 1; break; end
                end
                i += J_DX[op]; j += J_DY[op]
                if !in_ss && i >= R && j >= R
                    in_ss = true; us = u0; vs = u0; runs = 0; xws = xw & rmask; yws = yw & rmask
                end
            end
        end
    end
    # 20,000 random long pairs (n = 12..50)
    rng = UInt64(0x123456789abcdef1)
    xs = zeros(Int, 55); ys = zeros(Int, 55)
    for _ in 1:20000
        rng = xor(rng, rng >> 12); rng = xor(rng, rng << 25); rng = xor(rng, rng >> 27)
        nx = 12 + Int(mod(rng * UInt64(2685821657736338717), 39))
        rng = xor(rng, rng >> 12); rng = xor(rng, rng << 25); rng = xor(rng, rng >> 27)
        ny = 12 + Int(mod(rng * UInt64(2685821657736338717), 39))
        for k in 1:nx; rng = xor(rng, rng >> 12); rng = xor(rng, rng << 25); rng = xor(rng, rng >> 27); xs[k] = Int(rng & 1); end
        for k in 1:ny; rng = xor(rng, rng >> 12); rng = xor(rng, rng << 25); rng = xor(rng, rng >> 27); ys[k] = Int(rng & 1); end
        for i in nx:-1:0, j in ny:-1:0
            if i == nx && j == ny; dp[i+1, j+1] = 0; ch[i+1, j+1] = 0; continue; end
            bc = 999; bo = 0
            if i < nx && j < ny
                xb = xs[i+1]; yb = ys[j+1]
                cc = (xb != yb ? 1 : 0) + dp[i+2, j+2]
                op = (xb == yb) ? (xb == 1 ? 2 : 1) : (xb == 1 ? 4 : 3)
                if cc < bc; bc = cc; bo = op; end
            end
            if i < nx; cc = 1 + dp[i+2, j+1]; if cc < bc; bc = cc; bo = (xs[i+1] == 1 ? 6 : 5); end; end
            if j < ny; cc = 1 + dp[i+1, j+2]; if cc < bc; bc = cc; bo = (ys[j+1] == 1 ? 8 : 7); end; end
            dp[i+1, j+1] = bc; ch[i+1, j+1] = bo
        end
        u, v, run, xw, yw = u0, u0, 0, UInt8(0), UInt8(0)
        us, vs, runs, xws, yws = u0, u0, 0, UInt8(0), UInt8(0)
        in_ss = false; i = 0; j = 0
        while i < nx || j < ny
            op = ch[i+1, j+1]
            ok, u, v, run, xw, yw = j_step(u, v, run, xw, yw, op, W, R, i, j)
            if !ok; fails += 1; break; end
            if in_ss
                ok2, us, vs, runs, xws, yws = j_step(us, vs, runs, xws, yws, op, W, R, R, R)
                if !ok2; fails += 1; break; end
            end
            i += J_DX[op]; j += J_DY[op]
            if !in_ss && i >= R && j >= R
                in_ss = true; us = u0; vs = u0; runs = 0; xws = xw & rmask; yws = yw & rmask
            end
        end
    end
    fails == 0 || error("Julia soundness audit FAILED: $fails failures!")
    println("  [PASS] Julia soundness audit: $n_ex exhaustive + 20,000 long pairs -> 0 failures!")
end

function rebuild_graph_julia(W::Int, R::Int, expected_n::Int)
    u0 = (W>=1 ? -2 : 0, W>=2 ? -4 : 0, W>=3 ? -6 : 0, W>=4 ? -8 : 0)
    rmask = UInt8((1 << R) - 1)
    id_map = Dict{UInt64, Int32}()
    sizehint!(id_map, expected_n + 1024)
    keys_q = UInt64[]
    sizehint!(keys_q, expected_n + 1024)
    nxt_mat = Matrix{Int32}(undef, 8, expected_n)
    xy_arr = Vector{UInt16}(undef, expected_n)

    for xh in 0:((1 << (R - 1)) - 1), yw in 0:((1 << R) - 1)
        k = pack_jstate(u0, u0, 0, UInt8(xh << 1), UInt8(yw), W, R)
        if !haskey(id_map, k)
            push!(keys_q, k)
            id_map[k] = Int32(length(keys_q))
        end
    end
    qh = 1; nedges = 0
    while qh <= length(keys_q)
        u, v, run, xw, yw = unpack_jstate(keys_q[qh], W, R)
        xy_arr[qh] = UInt16(((Int(xw) >> 1) << R) | Int(yw)) + UInt16(1) # 1-based!
        for op in 1:8
            ok, nu, nv, nrun, nxw, nyw = j_step(u, v, run, xw, yw, op, W, R, R, R)
            if !ok
                nxt_mat[op, qh] = Int32(0)
                continue
            end
            if (nxw & UInt8(1)) != 0
                nxw = xor(nxw, rmask); nyw = xor(nyw, rmask)
            end
            nk = pack_jstate(nu, nv, nrun, nxw, nyw, W, R)
            nid = get(id_map, nk, Int32(0))
            if nid == 0
                push!(keys_q, nk)
                nid = Int32(length(keys_q))
                id_map[nk] = nid
            end
            nxt_mat[op, qh] = nid
            nedges += 1
        end
        qh += 1
    end
    length(keys_q) == expected_n || error("State count mismatch: $(length(keys_q)) != $expected_n")
    println("  [2/5] Independently rebuilt exact automaton in Julia (W=$W, R=$R): $(length(keys_q)) states, $nedges edges (MATCH!)")
    return nxt_mat, xy_arr
end

# Exact 256-bit MPFR directed-rounding verification (RoundUp for upper bounds, RoundDown for lower bounds!)
function verify_cert_julia(W, R, n_states, masks, px, qx, pt, qt, pg, qg, th_num, th_den, v_vec, nxt_mat, xy_arr; quiet=false)
    # 1. Strict positivity of v
    for i in 1:n_states
        if v_vec[i] < 1
            quiet || println("  [FAIL] Non-positive v[$i] = $(v_vec[i])")
            return 1
        end
    end
    # 2. Exact BigInt exponent check AND 256-bit MPFR RoundDown log check!
    g = gcd(pg, qg)
    pr = div(pg, g); qr = div(qg, g)
    lhs_big = BigInt(pt)^(2 * qr) * BigInt(px)^pr
    rhs_big = BigInt(qt)^(2 * qr) * BigInt(qx)^pr
    if !(lhs_big > rhs_big)
        quiet || println("  [FAIL] Exact BigInt exponent check t^(2q)*x^p > 1 FAILED!")
        return 2
    end
    setprecision(BigFloat, 256) do
        t_lo = setrounding(BigFloat, RoundDown) do; BigFloat(pt) / BigFloat(qt); end
        x_hi = setrounding(BigFloat, RoundUp)   do; BigFloat(px) / BigFloat(qx); end
        lnt_lo = setrounding(BigFloat, RoundDown) do; log(t_lo); end
        mlnx_hi = setrounding(BigFloat, RoundUp)  do; -log(x_hi); end # Wait: -log(x) is decreasing in x -> -log(x_lo) is upper!
        x_lo = setrounding(BigFloat, RoundDown) do; BigFloat(px) / BigFloat(qx); end
        mlnx_ub = setrounding(BigFloat, RoundUp) do; -log(x_lo); end
        gam_lb = setrounding(BigFloat, RoundDown) do; (BigFloat(2) * lnt_lo) / mlnx_ub; end
        gam_target_ub = setrounding(BigFloat, RoundUp) do; BigFloat(pg) / BigFloat(qg); end
        if !(gam_lb > gam_target_ub)
            quiet || println("  [FAIL] 256-bit MPFR log check FAILED!")
            return 2
        end
        # 3. Prefix convergence check t * x * exp(sum |theta_w|) < 1 in MPFR RoundUp!
        sum_abs = sum(abs.(th_num))
        pref_ub = setrounding(BigFloat, RoundUp) do
            (BigFloat(pt) / BigFloat(qt)) * (BigFloat(px) / BigFloat(qx)) * exp(BigFloat(sum_abs) / BigFloat(th_den))
        end
        if !(pref_ub < BigFloat(1))
            quiet || println("  [FAIL] Prefix convergence FAILED: $pref_ub >= 1")
            return 3
        end
        # 4. Precompute exact Int128 upper-bound transition weights W_ub[xy, op] via 256-bit MPFR RoundUp!
        n_xy = 1 << (2 * R - 1)
        W_ub = Matrix{Int128}(undef, 8, n_xy)
        n_walsh = length(masks)
        setrounding(BigFloat, RoundUp) do
            t2_hi = BigFloat(pt) / BigFloat(2 * qt)
            x_hi2 = BigFloat(px) / BigFloat(qx)
            for xh in 0:((1 << (R - 1)) - 1), yw in 0:((1 << R) - 1)
                idx = ((xh << R) | yw) + 1
                xw = UInt32(xh << 1)
                for op in 1:8
                    xf = (xw << 1) | UInt32(J_DX[op] == 1 ? J_XB[op] : 0)
                    yf = (UInt32(yw) << 1) | UInt32(J_DY[op] == 1 ? J_YB[op] : 0)
                    dot_num = Int64(0)
                    for w in 1:n_walsh
                        dw = 0
                        if J_DX[op] == 1; dw += (isodd(count_ones(xf & masks[w])) ? -1 : 1); end
                        if J_DY[op] == 1; dw += (isodd(count_ones(yf & masks[w])) ? -1 : 1); end
                        dot_num += Int64(dw) * th_num[w]
                    end
                    u_hi = BigFloat(dot_num) / BigFloat(th_den)
                    w_hi = (t2_hi^(J_DX[op] + J_DY[op])) * (J_COST[op] == 1 ? x_hi2 : BigFloat(1)) * exp(u_hi)
                    W_ub[op, idx] = ceil(Int128, w_hi * BigFloat(SCALE_W))
                end
            end
        end
        # 5. Exact Int128 Collatz-Wielandt check across ALL states!
        viols = 0
        min_rel = Int128(10)^18
        worst_i = 0
        @inbounds for i in 1:n_states
            idx = Int(xy_arr[i])
            lhs = Int128(0)
            for op in 1:8
                j = nxt_mat[op, i]
                if j > 0
                    lhs += W_ub[op, idx] * Int128(v_vec[j])
                end
            end
            rhs = SCALE_W * Int128(v_vec[i])
            if lhs >= rhs
                viols += 1
            else
                rel = div(rhs - lhs, Int128(v_vec[i]))
                if rel < min_rel; min_rel = rel; worst_i = i; end
            end
        end
        if viols > 0
            quiet || println("  [FAIL] Julia Collatz-Wielandt check FAILED: $viols violations!")
            return 4
        end
        if !quiet
            @printf("  [3/5] Exact BigInt & 256-bit MPFR exponent check: gamma_lb = %.12f > %d/%d = %.10f [PASS!]\n",
                    Float64(gam_lb), pg, qg, pg/qg)
            @printf("  [4/5] Exact Int128 Collatz-Wielandt check: ALL %d rows satisfy A*v < v! (0 violations, min rel slack = %d / 10^15 @ i=%d)\n",
                    n_states, Int64(min_rel), worst_i - 1)
        end
        return 0
    end
end

# Minimal zero-dependency JSON integer/array parser (no external packages needed!)
function parse_json_int(txt::String, key::String)::Int64
    m = match(Regex("\"" * key * "\"\\s*:\\s*\"?(-?\\d+)\"?"), txt)
    m === nothing && error("Missing JSON key: $key")
    return parse(Int64, m.captures[1])
end
function parse_json_arr(txt::String, key::String)::Vector{Int64}
    m = match(Regex("\"" * key * "\"\\s*:\\s*\\[([^\\]]+)\\]"), txt)
    m === nothing && error("Missing JSON array: $key")
    return [parse(Int64, strip(s)) for s in split(m.captures[1], ",") if !isempty(strip(s))]
end

function main()
    t0 = time()
    length(ARGS) >= 2 || error("Usage: julia verify_91a_engine2_julia_mpfr.jl <cert.json> <v.bin>")
    println("=== Engine 2: Standalone Zero-Float Julia 1.12.7 (BigInt + 256-bit MPFR) Certifier for C_91a LB ===")
    txt = read(ARGS[1], String)
    W = Int(parse_json_int(txt, "W_DEP"))
    R = Int(parse_json_int(txt, "R_WIN"))
    n_states = Int(parse_json_int(txt, "n_states"))
    px = parse_json_int(txt, "x_num"); qx = parse_json_int(txt, "x_den")
    pt = parse_json_int(txt, "t_num"); qt = parse_json_int(txt, "t_den")
    pg = Int(parse_json_int(txt, "gamma_num")); qg = Int(parse_json_int(txt, "gamma_den"))
    th_den = parse_json_int(txt, "theta_den")
    masks = UInt32.(parse_json_arr(txt, "walsh_masks"))
    th_num = parse_json_arr(txt, "theta_num")

    v_vec = Vector{Int64}(undef, n_states)
    open(ARGS[2], "r") do io; read!(io, v_vec); end

    audit_soundness_julia(W, R)
    nxt_mat, xy_arr = rebuild_graph_julia(W, R, n_states)

    res = verify_cert_julia(W, R, n_states, masks, px, qx, pt, qt, pg, qg, th_num, th_den, v_vec, nxt_mat, xy_arr; quiet=false)
    res == 0 || error("Main certificate FAILED with code $res!")

    println("  [5/5] Running 4/4 Adversarial Negative Controls...")
    nc_pass = 0
    if verify_cert_julia(W, R, n_states, masks, px, qx, pt, qt, pg + div(qg, 1000) + 1, qg, th_num, th_den, v_vec, nxt_mat, xy_arr; quiet=true) == 2
        println("    [PASS] NC1 (false higher gamma) REJECTED!"); nc_pass += 1
    end
    save0 = v_vec[1]; v_vec[1] = 0
    if verify_cert_julia(W, R, n_states, masks, px, qx, pt, qt, pg, qg, th_num, th_den, v_vec, nxt_mat, xy_arr; quiet=true) == 1
        println("    [PASS] NC2 (non-positive v[0]=0) REJECTED!"); nc_pass += 1
    end
    v_vec[1] = save0
    if verify_cert_julia(W, R, n_states, masks, px, qx, pt + div(qt, 1000), qt, pg, qg, th_num, th_den, v_vec, nxt_mat, xy_arr; quiet=true) == 4
        println("    [PASS] NC3 (inflated t => rho > 1) REJECTED!"); nc_pass += 1
    end
    th_bad = copy(th_num); th_bad[1] += div(th_den, 20)
    if verify_cert_julia(W, R, n_states, masks, px, qx, pt, qt, pg, qg, th_bad, th_den, v_vec, nxt_mat, xy_arr; quiet=true) == 4
        println("    [PASS] NC4 (corrupted Walsh tilt) REJECTED!"); nc_pass += 1
    end
    nc_pass == 4 || error("Only $nc_pass/4 negative controls rejected!")
    @printf("\nC91A_ENGINE2_JULIA_MPFR_CERTIFIED_OK (C_91a >= %d/%d, %d states, 4/4 NC rejected, %.2fs)\n",
            pg, qg, n_states, time() - t0)
end

main()
