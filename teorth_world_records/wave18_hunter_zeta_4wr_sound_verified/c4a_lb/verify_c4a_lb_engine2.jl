#!/usr/bin/env julia
#=
Engine 2 Pure-Stdlib Julia Independent Verifier for WR #61 (C_4a LB — Ternary Cap Set Constant).

Hardened Referee-Grade Guarantees:
  - ZERO `@assert`, ZERO `Float64`/`Float32`/`Float16`, ZERO float literals, ZERO non-stdlib packages.
  - Built-in strict recursive-descent JSON parser rejecting any JSON floating-point number or duplicate key.
  - 100% exact `BigInt` / `Rational{BigInt}` arithmetic across all 6 mathematical layers.
  - Strict exact-key schema whitelisting, duplicate-index rejection, non-vacuity & premise-direction guards.
  - 8 genuine end-to-end forged negative controls ALL REJECTED.
=#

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
    require_cond(p.pos <= length(p.s) && p.s[p.pos] == 0x22, "JSON: expected '\"'")
    p.pos += 1
    out = UInt8[]
    n = length(p.s)
    while p.pos <= n
        b = p.s[p.pos]
        p.pos += 1
        if b == 0x22
            return String(out)
        elseif b == 0x5c
            require_cond(p.pos <= n, "JSON: truncated escape")
            e = p.s[p.pos]
            p.pos += 1
            if e == 0x22 || e == 0x5c || e == 0x2f
                push!(out, e)
            elseif e == 0x6e
                push!(out, 0x0a)
            elseif e == 0x72
                push!(out, 0x0d)
            elseif e == 0x74
                push!(out, 0x09)
            else
                throw(CertRejectError("JSON: unsupported escape"))
            end
        else
            push!(out, b)
        end
    end
    throw(CertRejectError("JSON: unterminated string"))
end

function jp_parse_int(p::JsonParser)::BigInt
    start = p.pos
    n = length(p.s)
    if p.pos <= n && p.s[p.pos] == 0x2d
        p.pos += 1
    end
    d_start = p.pos
    while p.pos <= n && (0x30 <= p.s[p.pos] <= 0x39)
        p.pos += 1
    end
    require_cond(p.pos > d_start, "JSON: invalid integer")
    if p.pos <= n && (p.s[p.pos] == 0x2e || p.s[p.pos] == 0x65 || p.s[p.pos] == 0x45)
        throw(CertRejectError("JSON: forbidden floating-point number detected"))
    end
    return parse(BigInt, String(p.s[start:p.pos-1]))
end

function jp_parse_value(p::JsonParser)::Any
    jp_skip_ws(p)
    require_cond(p.pos <= length(p.s), "JSON: unexpected EOF")
    b = p.s[p.pos]
    if b == 0x7b # '{'
        p.pos += 1
        obj = Dict{String,Any}()
        jp_skip_ws(p)
        if p.pos <= length(p.s) && p.s[p.pos] == 0x7d
            p.pos += 1
            return obj
        end
        while true
            jp_skip_ws(p)
            k = jp_parse_string(p)
            require_cond(!haskey(obj, k), "JSON: duplicate object key '$k'")
            jp_skip_ws(p)
            require_cond(p.pos <= length(p.s) && p.s[p.pos] == 0x3a, "JSON: expected ':'")
            p.pos += 1
            obj[k] = jp_parse_value(p)
            jp_skip_ws(p)
            require_cond(p.pos <= length(p.s), "JSON: unexpected EOF in object")
            nb = p.s[p.pos]
            p.pos += 1
            if nb == 0x7d
                return obj
            elseif nb != 0x2c
                throw(CertRejectError("JSON: expected ',' or '}'"))
            end
        end
    elseif b == 0x5b # '['
        p.pos += 1
        arr = Any[]
        jp_skip_ws(p)
        if p.pos <= length(p.s) && p.s[p.pos] == 0x5d
            p.pos += 1
            return arr
        end
        while true
            push!(arr, jp_parse_value(p))
            jp_skip_ws(p)
            require_cond(p.pos <= length(p.s), "JSON: unexpected EOF in array")
            nb = p.s[p.pos]
            p.pos += 1
            if nb == 0x5d
                return arr
            elseif nb != 0x2c
                throw(CertRejectError("JSON: expected ',' or ']'"))
            end
        end
    elseif b == 0x22
        return jp_parse_string(p)
    elseif b == 0x2d || (0x30 <= b <= 0x39)
        return jp_parse_int(p)
    elseif b == 0x74 && p.pos + 3 <= length(p.s) && String(p.s[p.pos:p.pos+3]) == "true"
        p.pos += 4
        return true
    elseif b == 0x66 && p.pos + 4 <= length(p.s) && String(p.s[p.pos:p.pos+4]) == "false"
        p.pos += 5
        return false
    elseif b == 0x6e && p.pos + 3 <= length(p.s) && String(p.s[p.pos:p.pos+3]) == "null"
        p.pos += 4
        return nothing
    else
        throw(CertRejectError("JSON: unexpected byte $(b)"))
    end
end

function parse_strict_json(raw::String)
    p = JsonParser(Vector{UInt8}(codeunits(raw)), 1)
    val = jp_parse_value(p)
    jp_skip_ws(p)
    require_cond(p.pos > length(p.s), "JSON: trailing garbage")
    return val
end

# ==================== Schema & Exact Rational Helpers ====================
function check_exact_keys(obj, expected::Set{String}, label::String)
    require_cond(obj isa Dict{String,Any}, "$label: must be JSON object")
    got = Set{String}(keys(obj))
    if got != expected
        throw(CertRejectError("$label: key mismatch"))
    end
end

function as_bigint(x, label::String)::BigInt
    require_cond(x isa BigInt, "$label: expected exact integer")
    return x::BigInt
end

function as_int(x, label::String)::Int
    bx = as_bigint(x, label)
    require_cond(typemin(Int) <= bx <= typemax(Int), "$label: integer out of Int range")
    return Int(bx)
end

function parse_rat(x, label::String)::Rational{BigInt}
    require_cond(x isa String, "$label: expected fraction string")
    parts = split(x::String, "/")
    require_cond(length(parts) == 2, "$label: malformed fraction string")
    num = try parse(BigInt, parts[1]) catch; throw(CertRejectError("$label: bad numerator")) end
    den = try parse(BigInt, parts[2]) catch; throw(CertRejectError("$label: bad denominator")) end
    require_cond(den > 0, "$label: denominator must be positive")
    return num // den
end

# ==================== Layer 1: FlagTable (2,2,2,2,2) at m = 4 ====================
function verify_flag_table(ft)
    check_exact_keys(ft, Set(["widths","residual_m","n_profiles","nonzero_masks","expected_edges","expected_mass","eta"]), "flag_table")
    ws = ft["widths"]
    require_cond(ws isa Vector{Any} && length(ws) == 5 && all(as_int(v, "w") == 2 for v in ws), "flag_table: widths != [2,2,2,2,2]")
    require_cond(as_int(ft["residual_m"], "m") == 4, "flag_table: residual_m != 4")
    n_prof = as_int(ft["n_profiles"], "n_profiles")
    require_cond(n_prof == 3125, "flag_table: n_profiles != 3125")

    nz = ft["nonzero_masks"]
    require_cond(nz isa Vector{Any} && !isempty(nz), "flag_table: empty nonzero_masks")
    masks = zeros(Int, n_prof)
    seen = Set{Int}()
    for entry in nz
        require_cond(entry isa Vector{Any} && length(entry) == 2, "flag_table: bad mask entry")
        idx = as_int(entry[1], "idx")
        mk = as_int(entry[2], "mk")
        require_cond(0 <= idx < n_prof, "flag_table: idx out of range")
        require_cond(0 < mk < (1 << 15), "flag_table: invalid mask")
        require_cond(!(idx in seen), "flag_table: duplicate profile idx $idx")
        push!(seen, idx)
        masks[idx + 1] = mk
    end

    rad = (1, 5, 25, 125, 625)
    bit_off = (0, 3, 6, 9, 12)
    dsize_t = (0, 1, 1, 1, 2)
    span_t = (BigInt(1), BigInt(15), BigInt(210), BigInt(2520), BigInt(20160))

    function get_digs(p::Int)
        return ((p ÷ 1) % 5, (p ÷ 5) % 5, (p ÷ 25) % 5, (p ÷ 125) % 5, (p ÷ 625) % 5)
    end

    function rises_of(p::Int)
        ds = get_digs(p)
        out = Tuple{Int,Int,Int,Int}[]
        for j in 1:5
            v = ds[j]
            if v == 0
                for nv in 1:3
                    push!(out, (bit_off[j] + nv - 1, j - 1, nv, p + nv * rad[j]))
                end
            elseif v != 4
                push!(out, (bit_off[j], j - 1, 4, p + (4 - v) * rad[j]))
            end
        end
        return out
    end

    function has_rise(p::Int, j0::Int, nv::Int)::Bool
        mk = masks[p + 1]
        if mk == 0
            return false
        end
        v = (p ÷ rad[j0 + 1]) % 5
        b = (v != 0) ? bit_off[j0 + 1] : (bit_off[j0 + 1] + nv - 1)
        return ((mk >> b) & 1) == 1
    end

    edge_cnt = 0
    total_mass = BigInt(0)
    in_blks = [Int[] for _ in 1:n_prof]

    for p in 0:(n_prof - 1)
        mk = masks[p + 1]
        if mk == 0
            continue
        end
        ds = get_digs(p)
        sz = (dsize_t[ds[1] + 1], dsize_t[ds[2] + 1], dsize_t[ds[3] + 1], dsize_t[ds[4] + 1], dsize_t[ds[5] + 1])
        r = sz[1] + sz[2] + sz[3] + sz[4] + sz[5]
        require_cond(r <= 4, "flag_table: rank > 4 at $p")
        fa = (
            (2 - sz[2]) + (2 - sz[3]) + (2 - sz[4]) + (2 - sz[5]),
            (2 - sz[3]) + (2 - sz[4]) + (2 - sz[5]),
            (2 - sz[4]) + (2 - sz[5]),
            (2 - sz[5]),
            0,
        )
        sh = sz[1] * fa[1] + sz[2] * fa[2] + sz[3] * fa[3] + sz[4] * fa[4]
        sw = span_t[r + 1]
        sel = Tuple{Int,Int,Int,Int}[]
        used_mk = 0
        for e in rises_of(p)
            if ((mk >> e[1]) & 1) == 1
                push!(sel, e)
                used_mk |= (1 << e[1])
            end
        end
        require_cond(used_mk == mk, "flag_table: invalid bits at $p")
        require_cond(1 <= length(sel) <= 2, "flag_table: outdeg violation at $p")
        blk0 = sel[1][2]
        for e in sel
            require_cond(e[2] == blk0, "flag_table: multi outgoing blocks at $p")
            edge_cnt += 1
            total_mass += (BigInt(1) << (sh + r + fa[e[2] + 1])) * sw
            push!(in_blks[e[4] + 1], e[2])
        end
    end

    for q in 1:n_prof
        bl = in_blks[q]
        if !isempty(bl)
            require_cond(length(bl) <= 2, "flag_table: indeg > 2 at $(q-1)")
            b0 = bl[1]
            for j in bl
                require_cond(j == b0, "flag_table: multi incoming blocks at $(q-1)")
            end
        end
    end

    for p in 0:(n_prof - 1)
        ds = get_digs(p)
        r = dsize_t[ds[1] + 1] + dsize_t[ds[2] + 1] + dsize_t[ds[3] + 1] + dsize_t[ds[4] + 1] + dsize_t[ds[5] + 1]
        if r > 3
            continue
        end
        nxt = rises_of(p)
        ln = length(nxt)
        adj = falses(ln, ln)
        for a in 1:ln
            ix = nxt[a][2]
            x = nxt[a][4]
            for b in 1:ln
                if a == b
                    continue
                end
                iy = nxt[b][2]
                vy = nxt[b][3]
                vv = (ix == iy) ? 4 : vy
                if has_rise(x, iy, vv)
                    adj[a, b] = true
                end
            end
        end
        for a in 1:ln
            for b in 1:ln
                if adj[a, b]
                    if adj[b, a]
                        require_cond(nxt[a][2] == nxt[b][2], "flag_table: cross-block 2-cycle at $p")
                    end
                    for c in 1:ln
                        if adj[b, c] && adj[c, a]
                            throw(CertRejectError("flag_table: directed 3-cycle at $p"))
                        end
                    end
                end
            end
        end
    end

    require_cond(edge_cnt == as_int(ft["expected_edges"], "edges") && edge_cnt > 0, "flag_table: edge count mismatch")
    require_cond(total_mass == as_bigint(ft["expected_mass"], "mass") && total_mass > 0, "flag_table: mass mismatch")
    eta_calc = (BigInt(31) // BigInt(32)) * (total_mass // (BigInt(1) << 50))
    eta_decl = parse_rat(ft["eta"], "flag_table.eta")
    require_cond(eta_decl > 0 && eta_decl <= eta_calc, "flag_table: eta exceeds certified value")
    return eta_decl, edge_cnt, total_mass
end

# ==================== Layer 2: Distance-4 Partition Pivot Code ====================
function verify_pivot_code(pc)
    check_exact_keys(pc, Set(["k","n","s_max","block_c","euler_terms","codewords","B_cert"]), "pivot_code")
    k = as_int(pc["k"], "k")
    n = as_int(pc["n"], "n")
    s_max = as_int(pc["s_max"], "s_max")
    c_blk = as_int(pc["block_c"], "block_c")
    eu_t = as_int(pc["euler_terms"], "euler_terms")
    cws = pc["codewords"]

    require_cond(1 <= k <= 100 && k < n <= 200 && 0 <= s_max <= 1000, "pivot_code: invalid (k,n,s_max)")
    require_cond(127 <= c_blk <= 100000 && isodd(c_blk), "pivot_code: block_c must be odd in [127, 100000]")
    require_cond(c_blk + k - n > k, "pivot_code: binomial tails overlap")
    require_cond(1 <= eu_t <= 200, "pivot_code: euler_terms out of range")
    require_cond(cws isa Vector{Any} && !isempty(cws), "pivot_code: empty codewords")

    seen_bm = Set{BigInt}()
    all_dels = BigInt[]
    sizehint!(all_dels, length(cws) * k)
    area_num = BigInt(0)
    lim_bm = BigInt(1) << n

    for (idx, entry) in enumerate(cws)
        require_cond(entry isa Vector{Any} && length(entry) == 2, "pivot_code: bad codeword at $idx")
        s_decl = as_int(entry[1], "s")
        bm = as_bigint(entry[2], "bm")
        require_cond(0 <= s_decl <= s_max, "pivot_code: shift out of range")
        require_cond(0 < bm < lim_bm, "pivot_code: bitmask out of range")
        require_cond(!(bm in seen_bm), "pivot_code: duplicate bitmask")
        push!(seen_bm, bm)

        bits = Int[]
        for pos in 0:(n - 1)
            if ((bm >> pos) & BigInt(1)) == BigInt(1)
                push!(bits, pos)
            end
        end
        require_cond(length(bits) == k, "pivot_code: popcount != k")
        s_calc = 0
        for r in 1:k
            s_calc += bits[r] - (r - 1)
        end
        require_cond(s_calc == s_decl, "pivot_code: shift mismatch")
        area_num += BigInt(1) << (s_max - s_calc)
        for pos in bits
            push!(all_dels, xor(bm, BigInt(1) << pos))
        end
    end

    sort!(all_dels)
    require_cond(length(all_dels) == length(cws) * k, "pivot_code: deletion count mismatch")
    for i in 1:(length(all_dels) - 1)
        require_cond(all_dels[i] < all_dels[i + 1], "pivot_code: distance-2 collision detected")
    end

    area = area_num // (BigInt(1) << s_max)
    euler = ((BigInt(1) << eu_t) - BigInt(1)) // (BigInt(1) << eu_t)
    for i in 1:eu_t
        euler *= ((BigInt(1) << i) - BigInt(1)) // (BigInt(1) << i)
    end
    tail = BigInt(0)
    for j in 0:(k - 1)
        tail += binomial(BigInt(c_blk), BigInt(j))
    end
    for j in (c_blk + k - n):c_blk
        tail += binomial(BigInt(c_blk), BigInt(j))
    end
    B_exact = euler * area * (((BigInt(1) << c_blk) - tail) // (BigInt(1) << c_blk))
    B_decl = parse_rat(pc["B_cert"], "pivot_code.B_cert")
    require_cond(B_decl > 0 && B_decl < B_exact, "pivot_code: B_cert >= certified B_exact")
    return B_decl, c_blk, length(cws), area
end

# ==================== Layer 3: Sync27 Exhaustive 19,683 Triples ====================
function verify_walk_27(wk)
    check_exact_keys(wk, Set(["t1","t2","dim","atoms","S1_0","S1_1","V1_0","V1_L","S2_0","S2_1","V2_0","V2_L"]), "walk_27")
    require_cond(as_int(wk["t1"], "t1") == 13 && as_int(wk["t2"], "t2") == 14 && as_int(wk["dim"], "dim") == 964, "walk_27: bad dims")
    atoms_raw = wk["atoms"]
    require_cond(atoms_raw isa Vector{Any} && length(atoms_raw) == 27, "walk_27: must have 27 atoms")
    atoms = [as_int(a, "atom") for a in atoms_raw]
    require_cond(all(0 <= a < 256 for a in atoms) && length(Set(atoms)) == 27, "walk_27: invalid or duplicate atoms")

    exp_vecs = Dict(
        "S1_0" => [-8, -8, 10, -2, 16, 16], "S1_1" => [0, 6, 5, 1, 0, -6],
        "V1_0" => [-10, -12, 12, -1, 19, 23], "V1_L" => [0, 6, 5, 1, 0, -6],
        "S2_0" => [0, 6, 2, 4, 0, -6], "S2_1" => [-8, -8, 2, 6, 16, 16],
        "V2_0" => [-9, 3, 9, -2, 4, -8], "V2_L" => [-8, -8, 2, 6, 15, 16],
    )
    vecs = Dict{String,Vector{Int}}()
    for (kn, ev) in exp_vecs
        raw_v = wk[kn]
        require_cond(raw_v isa Vector{Any} && length(raw_v) == 6, "walk_27: bad score vector $kn")
        iv = [as_int(x, kn) for x in raw_v]
        require_cond(iv == ev, "walk_27: score vector $kn tampered")
        vecs[kn] = iv
    end

    src0(r::Int) = r & 1
    dst0(r::Int) = 1 - ((r >> 1) & 1)
    marks(r::Int) = ((r >> 2) & 1) + ((r >> 3) & 1) + ((r >> 5) & 1) + ((r >> 6) & 1) + ((r >> 7) & 1)
    cls_tbl = Dict(0 => 1, 31 => 2, 130 => 3, 1021 => 4, 1120 => 5, 1141 => 6, 151 => 7)
    cls_counts = zeros(Int, 7)
    cls_map = Dict{Int,Int}()
    blocker = -1
    for a in atoms
        key = 1000 * src0(a) + 100 * dst0(a) + 10 * marks(a) + (1 - ((a >> 4) & 1))
        require_cond(haskey(cls_tbl, key), "walk_27: invalid atom class key $key")
        cid = cls_tbl[key]
        cls_counts[cid] += 1
        cls_map[a] = cid
        if cid == 7
            blocker = a
        end
    end
    require_cond(cls_counts == [1, 5, 5, 5, 5, 5, 1], "walk_27: invalid class histogram")

    sc1_0 = vcat(vecs["S1_0"] .+ 20, [20]); sc1_1 = vcat(vecs["S1_1"] .+ 20, [20])
    vc1_0 = vcat(vecs["V1_0"] .+ 20, [20]); vc1_L = vcat(vecs["V1_L"] .+ 20, [20])
    sc2_0 = vcat(vecs["S2_0"] .+ 20, [20]); sc2_1 = vcat(vecs["S2_1"] .+ 20, [20])
    vc2_0 = vcat(vecs["V2_0"] .+ 20, [20]); vc2_L = vcat(vecs["V2_L"] .+ 20, [20])

    checked = 0
    for x in atoms
        cx = cls_map[x]
        for y in atoms
            cy = cls_map[y]
            for z in atoms
                checked += 1
                if (((xor(x, y) & z) | (xor(y, z) & x)) & 252) != 0
                    continue
                end
                cz = cls_map[z]
                s0 = src0(x) + src0(y) + src0(z)
                d0 = dst0(x) + dst0(y) + dst0(z)
                s1 = ((x >> 1) & 1) + ((y >> 1) & 1) + ((z >> 1) & 1)
                d1 = (1 - src0(x)) + (1 - src0(y)) + (1 - src0(z))
                unb = (x != blocker && y != blocker && z != blocker)
                if s0 == 1
                    require_cond(d0 == 1 && unb && sc1_0[cx] + sc1_0[cy] + sc1_0[cz] <= 60 && vc1_0[cx] + vc1_0[cy] + vc1_0[cz] <= 59, "walk_27: half1 s0=1 fail")
                end
                if d0 == 2
                    require_cond(s0 == 2 && unb && sc2_0[cx] + sc2_0[cy] + sc2_0[cz] <= 60 && vc2_0[cx] + vc2_0[cy] + vc2_0[cz] <= 59, "walk_27: half1 d0=2 fail")
                end
                if s0 != 2 && d0 != 1
                    require_cond(x == y && y == z, "walk_27: half1 lock fail")
                end
                if s1 == 1
                    require_cond(d1 == 1 && unb && sc1_1[cx] + sc1_1[cy] + sc1_1[cz] <= 60 && vc1_L[cx] + vc1_L[cy] + vc1_L[cz] <= 60, "walk_27: half2 s1=1 fail")
                end
                if d1 == 2
                    require_cond(s1 == 2 && unb && sc2_1[cx] + sc2_1[cy] + sc2_1[cz] <= 60 && vc2_L[cx] + vc2_L[cy] + vc2_L[cz] <= 60, "walk_27: half2 d1=2 fail")
                end
                if s1 != 2 && d1 != 1
                    require_cond(x == y && y == z, "walk_27: half2 lock fail")
                end
            end
        end
    end
    require_cond(checked == 19683, "walk_27: checked != 19683")
    return checked, vecs
end

# ==================== Layers 4 & 5: Exact Rate Tests & 1,072-Digit Walk Matrices ====================
const S40 = BigInt(10) ^ 40

ceil_div(a::BigInt, b::BigInt)::BigInt = fld(a + b - BigInt(1), b)

function pow_up(num::BigInt, den::BigInt, e::BigInt)::BigInt
    require_cond(e >= 0, "pow_up: negative exponent")
    res = S40
    base = ceil_div(num * S40, den)
    ee = e
    while ee > 0
        if isodd(ee)
            res = ceil_div(res * base, S40)
        end
        ee >>= 1
        if ee > 0
            base = ceil_div(base * base, S40)
        end
    end
    return res
end

function pow_down(num::BigInt, den::BigInt, e::BigInt)::BigInt
    require_cond(e >= 0, "pow_down: negative exponent")
    res = S40
    base = fld(num * S40, den)
    ee = e
    while ee > 0
        if isodd(ee)
            res = fld(res * base, S40)
        end
        ee >>= 1
        if ee > 0
            base = fld(base * base, S40)
        end
    end
    return res
end

function rate_test_exact(z::Rational{BigInt}, x::Rational{BigInt}, b::BigInt, R::Rational{BigInt}, eta::Rational{BigInt}, B_cert::Rational{BigInt}, c_blk::BigInt)::Bool
    require_cond(z > 0 && x > 0 && R > 0 && b >= c_blk && isodd(b), "rate_test: invalid inputs")
    a = z * eta * b * x // BigInt(3)
    w = z * c_blk * B_cert // (BigInt(3) * b * x)
    w_lo = pow_down(numerator(w), denominator(w), c_blk)
    rhs_lo = fld(w_lo * numerator(a), denominator(a))
    if rhs_lo <= 0
        return false
    end
    Rb_up = pow_up(numerator(R), denominator(R), b)
    q_up = ceil_div(Rb_up * denominator(a), numerator(a))
    exp_lhs = c_blk * c_blk - BigInt(1)
    lhs_up = pow_up(q_up, S40, exp_lhs)
    return lhs_up < rhs_lo
end

function mmul2(A::Matrix{BigInt}, B::Matrix{BigInt})::Matrix{BigInt}
    return [
        A[1,1]*B[1,1] + A[1,2]*B[2,1]  A[1,1]*B[1,2] + A[1,2]*B[2,2];
        A[2,1]*B[1,1] + A[2,2]*B[2,1]  A[2,1]*B[1,2] + A[2,2]*B[2,2]
    ]
end

function mpow2(A::Matrix{BigInt}, e::Int)::Matrix{BigInt}
    R = BigInt[1 0; 0 1]
    B = A
    ee = e
    while ee > 0
        if (ee & 1) == 1
            R = mmul2(R, B)
        end
        ee >>= 1
        if ee > 0
            B = mmul2(B, B)
        end
    end
    return R
end

function eval_walk_27_exact(Xi::BigInt, Oi::BigInt, vecs::Dict{String,Vector{Int}})
    PORT1 = ((1,1), (1,1), (1,2), (2,1), (2,2), (2,2), (1,2))
    PORT2 = ((2,2), (2,2), (1,2), (2,1), (1,1), (1,1), (1,2))
    HOF = (1, 2, 1, 2, 1, 2, 2)
    S1_0 = vecs["S1_0"]; S1_1 = vecs["S1_1"]; V1_0 = vecs["V1_0"]; V1_L = vecs["V1_L"]
    S2_0 = vecs["S2_0"]; S2_1 = vecs["S2_1"]; V2_0 = vecs["V2_0"]; V2_L = vecs["V2_L"]

    cw = (
        (Oi^5, Oi^5, Oi^4, BigInt(0)),
        (BigInt(10)*Xi^3*Oi^2, BigInt(5)*Xi^3*Oi^2, BigInt(4)*Xi^3*Oi, BigInt(6)*Xi^2*Oi^2),
        (BigInt(5)*Xi^3*Oi^2, BigInt(5)*Xi^3*Oi^2, BigInt(2)*Xi^3*Oi, BigInt(3)*Xi^2*Oi^2),
        (BigInt(10)*Xi^2*Oi^3, BigInt(5)*Xi^2*Oi^3, BigInt(6)*Xi^2*Oi^2, BigInt(4)*Xi*Oi^3),
        (BigInt(5)*Xi^2*Oi^3, BigInt(5)*Xi^2*Oi^3, BigInt(3)*Xi^2*Oi^2, BigInt(2)*Xi*Oi^3),
        (BigInt(10)*Xi^4*Oi, BigInt(5)*Xi^4*Oi, BigInt(2)*Xi^4, BigInt(8)*Xi^3*Oi),
        (BigInt(2)*Xi^5, Xi^5, BigInt(0), BigInt(2)*Xi^4),
    )

    function sm(half::Int, kind::Int, af::Int)
        M = zeros(BigInt, 2, 2)
        for c in 1:7
            if af != 0 && HOF[c] != af
                continue
            end
            i, j = (half == 1) ? PORT1[c] : PORT2[c]
            M[i, j] += cw[c][kind]
        end
        return M
    end

    mid = mmul2(mpow2(sm(1, 1, 0), 12), mpow2(sm(2, 1, 0), 13))
    Ka = zeros(BigInt, 2, 2)
    for a in 1:2, d in 1:2
        P = mmul2(mmul2(sm(1, 2, a), mid), sm(2, 2 + d, 0))
        Ka[a, d] = P[1, 1] + P[2, 2]
    end

    function bad1(s0, s1, v0, vL)
        K = zeros(BigInt, 2, 2)
        for sp in 1:2, oc in 1:2
            dp = [Dict{Int,BigInt}(), Dict{Int,BigInt}()]
            for c in 1:6
                if HOF[c] == oc && PORT1[c][1] == sp
                    dst = dp[PORT1[c][2]]
                    dst[v0[c]] = get(dst, v0[c], BigInt(0)) + cw[c][2]
                end
            end
            for step in 1:25
                ndp = [Dict{Int,BigInt}(), Dict{Int,BigInt}()]
                pts, ksc = (step < 13) ? (PORT1, s0) : (PORT2, s1)
                agg = Dict{Tuple{Int,Int,Int},BigInt}()
                for c in 1:6
                    key = (pts[c][1], pts[c][2], ksc[c])
                    agg[key] = get(agg, key, BigInt(0)) + cw[c][1]
                end
                for ((ii, jj, ds), w) in agg
                    dst = ndp[jj]
                    for (sc, val) in dp[ii]
                        ns = sc + ds
                        dst[ns] = get(dst, ns, BigInt(0)) + val * w
                    end
                end
                dp = ndp
            end
            for c in 1:6
                if PORT2[c][2] == sp
                    sb = BigInt(0)
                    for (sc, val) in dp[PORT2[c][1]]
                        if sc + vL[c] < 0
                            sb += val
                        end
                    end
                    K[oc, 1] += sb * cw[c][3]
                    K[oc, 2] += sb * cw[c][4]
                end
            end
        end
        return K
    end

    function bad2()
        K = zeros(BigInt, 2, 2)
        for sp in 1:2, oc in 1:2
            dp = [Dict{Tuple{Int,Int},BigInt}(), Dict{Tuple{Int,Int},BigInt}()]
            for c in 1:6
                if HOF[c] == oc && PORT1[c][1] == sp
                    dst = dp[PORT1[c][2]]
                    key = (V1_0[c], V2_0[c])
                    dst[key] = get(dst, key, BigInt(0)) + cw[c][2]
                end
            end
            for step in 1:25
                ndp = [Dict{Tuple{Int,Int},BigInt}(), Dict{Tuple{Int,Int},BigInt}()]
                pts, k1, k2 = (step < 13) ? (PORT1, S1_0, S2_0) : (PORT2, S1_1, S2_1)
                agg = Dict{Tuple{Int,Int,Int,Int},BigInt}()
                for c in 1:6
                    key = (pts[c][1], pts[c][2], k1[c], k2[c])
                    agg[key] = get(agg, key, BigInt(0)) + cw[c][1]
                end
                for ((ii, jj, d1, d2), w) in agg
                    dst = ndp[jj]
                    for ((c1, c2), val) in dp[ii]
                        nk = (c1 + d1, c2 + d2)
                        dst[nk] = get(dst, nk, BigInt(0)) + val * w
                    end
                end
                dp = ndp
            end
            for c in 1:6
                if PORT2[c][2] == sp
                    d1, d2 = V1_L[c], V2_L[c]
                    sb = BigInt(0)
                    for ((c1, c2), val) in dp[PORT2[c][1]]
                        if (c1 + d1 < 0) || (c2 + d2 < 0)
                            sb += val
                        end
                    end
                    K[oc, 1] += sb * cw[c][3]
                    K[oc, 2] += sb * cw[c][4]
                end
            end
        end
        return K
    end

    B1 = bad1(S1_0, S1_1, V1_0, V1_L)
    B2 = bad1(S2_0, S2_1, V2_0, V2_L)
    K1 = Ka .- B1 .- B2
    K2 = Ka .- bad2()
    return K1, K2
end

function check_perron_2x2(K::Matrix{BigInt}, J_raw, X_scale::BigInt, t_rat::Rational{BigInt}, label::String)
    require_cond(J_raw isa Vector{Any} && length(J_raw) == 2, "$label: J bad shape")
    J = zeros(BigInt, 2, 2)
    for i in 1:2
        row = J_raw[i]
        require_cond(row isa Vector{Any} && length(row) == 2, "$label: J row bad shape")
        for j in 1:2
            v = as_bigint(row[j], "$label.J")
            require_cond(v > 0 && K[i, j] > 0, "$label: non-positive matrix entry")
            J[i, j] = v
        end
    end
    den_s = (X_scale ^ 134) * (numerator(t_rat) ^ 964)
    num_s = (BigInt(10) ^ 12) * (denominator(t_rat) ^ 964)
    for i in 1:2, j in 1:2
        require_cond(J[i, j] * den_s <= K[i, j] * num_s, "$label: J[$i,$j] exceeds scaled exact K")
    end
    J_thr = BigInt(10) ^ 12 + BigInt(1)
    require_cond(J[1, 1] < J_thr && J[1, 2] > 0, "$label: Perron precondition failed")
    require_cond((J_thr - J[1, 1]) * (J_thr - J[2, 2]) <= J[1, 2] * J[2, 1], "$label: Perron dominance failed")
end

function verify_cert(cert)
    check_exact_keys(cert, Set(["schema","constant","direction","flag_table","pivot_code","walk_27","bootstrap_rounds","target_1d","target_2d"]), "root")
    require_cond(cert["schema"] == "c4a_lb_capset_exact_v1", "root: invalid schema")
    require_cond(cert["constant"] == "C_4a" && cert["direction"] == "LB", "root: constant/direction mismatch")

    eta, edge_cnt, mass = verify_flag_table(cert["flag_table"])
    B_cert, c_blk, n_cw, area = verify_pivot_code(cert["pivot_code"])
    triples, vecs = verify_walk_27(cert["walk_27"])

    rounds = cert["bootstrap_rounds"]
    require_cond(rounds isa Vector{Any} && !isempty(rounds), "bootstrap_rounds: must be non-empty")

    prev_z = BigInt(2) // BigInt(1)
    for (idx, rd) in enumerate(rounds)
        r0 = idx - 1
        label = "round[$r0]"
        check_exact_keys(rd, Set(["round","z_in","b","s","v","p","q","X_scale","Xi","Oi","t_1d","J_1d","t_2d","J_2d"]), label)
        require_cond(as_int(rd["round"], "round") == r0, "$label: round index mismatch")
        z_in = parse_rat(rd["z_in"], "$label.z_in")
        if r0 == 0
            require_cond(z_in == BigInt(2) // BigInt(1), "$label: round 0 must start at z_in=2/1")
        else
            require_cond(z_in > 0 && z_in <= prev_z, "$label: z_in exceeds previous certified bound")
        end

        bs_raw = rd["b"]
        require_cond(bs_raw isa Vector{Any} && length(bs_raw) == 4, "$label: bad b vector")
        b_s = as_bigint(bs_raw[1], "b_s"); b_v = as_bigint(bs_raw[2], "b_v")
        b_p = as_bigint(bs_raw[3], "b_p"); b_q = as_bigint(bs_raw[4], "b_q")
        c_blk_bi = BigInt(c_blk)

        s = parse_rat(rd["s"], "$label.s")
        v = parse_rat(rd["v"], "$label.v")
        p = parse_rat(rd["p"], "$label.p")
        q = parse_rat(rd["q"], "$label.q")

        require_cond(rate_test_exact(z_in, BigInt(1)//BigInt(22), b_s, s, eta, B_cert, c_blk_bi), "$label: rate_test(s) failed")
        D_val = BigInt(12) + BigInt(44) * s
        require_cond(rate_test_exact(z_in, BigInt(1) // D_val, b_v, v, eta, B_cert, c_blk_bi), "$label: rate_test(v) failed")
        N_val = BigInt(48) + BigInt(2) * D_val * v
        require_cond(rate_test_exact(z_in, (BigInt(4) + BigInt(4) * z_in) // N_val, b_p, p, eta, B_cert, c_blk_bi), "$label: rate_test(p) failed")
        require_cond(rate_test_exact(z_in, BigInt(1)//BigInt(16), b_q, q, eta, B_cert, c_blk_bi), "$label: rate_test(q) failed")

        X_scale = as_bigint(rd["X_scale"], "$label.X_scale")
        Xi = as_bigint(rd["Xi"], "$label.Xi")
        Oi = as_bigint(rd["Oi"], "$label.Oi")
        require_cond(X_scale > 0 && Xi > 0 && Oi > 0, "$label: non-positive X_scale/Xi/Oi")
        require_cond((Xi // X_scale) < N_val * p, "$label: Xi/X_scale >= N*p")
        require_cond((Oi // X_scale) < BigInt(64) + BigInt(128) * q, "$label: Oi/X_scale >= 64+128*q")

        K1, K2 = eval_walk_27_exact(Xi, Oi, vecs)
        t1d = parse_rat(rd["t_1d"], "$label.t_1d")
        t2d = parse_rat(rd["t_2d"], "$label.t_2d")
        require_cond(t1d > 2 && t2d > 2, "$label: target <= 2")
        check_perron_2x2(K1, rd["J_1d"], X_scale, t1d, "$label.1D")
        check_perron_2x2(K2, rd["J_2d"], X_scale, t2d, "$label.2D")
        prev_z = t2d
    end

    t1d_fin = parse_rat(cert["target_1d"], "target_1d")
    t2d_fin = parse_rat(cert["target_2d"], "target_2d")
    last_t1d = parse_rat(rounds[end]["t_1d"], "last.t_1d")
    last_t2d = parse_rat(rounds[end]["t_2d"], "last.t_2d")
    require_cond(t1d_fin <= last_t1d && t2d_fin <= last_t2d, "root: claimed targets exceed final round")
    don_wr = BigInt(22297163382) // (BigInt(10) ^ 10)
    require_cond(t1d_fin > don_wr && t2d_fin > don_wr, "root: targets do not beat Don2026-4a")

    return (eta=eta, edges=edge_cnt, mass=mass, B_cert=B_cert, n_cw=n_cw, area=area, triples=triples, rounds=length(rounds), t1d=t1d_fin, t2d=t2d_fin)
end

function nc1_mut(c)
    c["bogus_key"] = BigInt(1)
end
function nc2_mut(c)
    push!(c["flag_table"]["nonzero_masks"], deepcopy(c["flag_table"]["nonzero_masks"][1]))
end
function nc3_mut(c)
    c["flag_table"]["nonzero_masks"][1][2] = BigInt(7)
end
function nc4_mut(c)
    s0 = c["pivot_code"]["codewords"][1][1]
    bm0 = c["pivot_code"]["codewords"][1][2]
    push!(c["pivot_code"]["codewords"], Any[s0 + BigInt(1), xor(bm0, BigInt(1) << 9) | (BigInt(1) << 10)])
end
function nc5_mut(c)
    c["walk_27"]["atoms"][1] = BigInt(255)
end
function nc6_mut(c)
    sf = parse_rat(c["bootstrap_rounds"][1]["s"], "nc6") + (BigInt(1) // BigInt(1000000))
    c["bootstrap_rounds"][1]["s"] = "$(numerator(sf))/$(denominator(sf))"
end
function nc7_mut(c)
    tf = parse_rat(c["bootstrap_rounds"][end]["t_2d"], "nc7") + (BigInt(1) // (BigInt(10) ^ 10))
    ts = "$(numerator(tf))/$(denominator(tf))"
    c["bootstrap_rounds"][end]["t_2d"] = ts
    c["target_2d"] = ts
end
function nc8_mut(c)
    zf = parse_rat(c["bootstrap_rounds"][2]["z_in"], "nc8") + (BigInt(1) // BigInt(1000000))
    c["bootstrap_rounds"][2]["z_in"] = "$(numerator(zf))/$(denominator(zf))"
end
function nc9_mut(c)
    # Exact Int64 3*b wraparound probe: 3 * 6148914691236517207 == 2^64 + 5!
    c["bootstrap_rounds"][1]["b"][2] = BigInt(6148914691236517207)
    c["bootstrap_rounds"][1]["v"] = "10000000000000000061329/10000000000000000000000"
end

function run_negative_controls(base_cert)
    controls = Tuple{String,Function}[
        ("NC1_unknown_root_key", nc1_mut),
        ("NC2_duplicate_flag_profile", nc2_mut),
        ("NC3_flag_table_outdeg3", nc3_mut),
        ("NC4_pivot_dist2_collision", nc4_mut),
        ("NC5_sync27_atom_tamper", nc5_mut),
        ("NC6_rate_test_s_inflation", nc6_mut),
        ("NC7_target_2d_overclaim", nc7_mut),
        ("NC8_bootstrap_chain_break", nc8_mut),
        ("NC9_int64_wrap_3b_attack", nc9_mut),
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
                rejected = true
                reason = err.msg
            else
                rethrow(err)
            end
        end
        require_cond(rejected, "NEGATIVE CONTROL FAILED TO REJECT: $name")
        passed += 1
        println("  [NC PASS $passed/$(length(controls))] $name -> REJECTED ($reason)")
    end
    return passed
end

function main()
    cert_path = isempty(ARGS) ? joinpath(@__DIR__, "c4a_lb_cert.json") : ARGS[1]
    raw = read(cert_path, String)
    cert = parse_strict_json(raw)
    res = verify_cert(cert)
    println("ENGINE 2 (JULIA PURE-STDLIB, ZERO-FLOAT, EXACT-BIGINT) PASS: C_4a LB (WR #61)")
    println("  FlagTable22222+: $(res.edges) edges, mass=$(res.mass), eta=$(res.eta)")
    println("  PivotCodeS34   : $(res.n_cw) codewords, area=$(res.area), B(127) > $(res.B_cert)")
    println("  Sync27 triples : $(res.triples)/19683 verified")
    println("  Bootstrap      : $(res.rounds) exact rational rounds")
    println("  Certified 1D   : C_4a > $(res.t1d)")
    println("  Certified 2D   : C_4a > $(res.t2d)")
    nc_ok = run_negative_controls(cert)
    println("  Negative ctrls : $nc_ok/$nc_ok forged certificates REJECTED")
end

main()
