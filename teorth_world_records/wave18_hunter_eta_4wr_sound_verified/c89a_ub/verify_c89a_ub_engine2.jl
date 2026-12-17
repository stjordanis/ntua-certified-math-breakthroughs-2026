#=
Engine 2 Independent Zero-Float Verifier for WR #65: C_89a UB (Ramsey Multiplicity of K_4).
100% pure stdlib Julia 1.12.7: ZERO using/import, ZERO @assert, ZERO BigFloat, ZERO Float16..64, ZERO float literals.
Strict recursive-descent JSON parser rejecting duplicate keys at any nesting level, decimal/scientific floats, NaN/Inf.
Exact 100% unconditional step-graphon verification:
  Stage 0: Deterministic O((n*q)^4) brute-force exact-BigInt equivalence self-test on n=8, q=6 (all 11 topologies + paws).
  Stage 1: Strict JSON & Int64/Rational{BigInt} schema validation (D <= 2^30, q <= 1024, W_a > 0).
  Stage 2: Exact Cc symmetry, zero-diagonal, 1-to-1 fractional-edge coverage, and [0, D] range checks.
  Stage 3: Pure exact integer computation of N_red + N_blue (with exact q^2 divisibility checks), verifying
           (N_red + N_blue) // ((q * W_sum)^4 * D^6) == claimed_c4_exact < claimed_upper_bound < 301388301229195 // 10^16.
  Stage 4: 13 built-in adversarial negative controls (all must throw CertRejectError).
=#

struct CertRejectError <: Exception
    msg::String
end

# =====================================================================
# Strict Recursive-Descent Zero-Float JSON Parser (Zero External Deps)
# =====================================================================
mutable struct JsonScanner
    bytes::Vector{UInt8}
    pos::Int
    len::Int
end

function skip_ws!(sc::JsonScanner)
    while sc.pos <= sc.len
        b = sc.bytes[sc.pos]
        if b == UInt8(' ') || b == UInt8('\t') || b == UInt8('\n') || b == UInt8('\r')
            sc.pos += 1
        else
            break
        end
    end
end

function parse_json_string!(sc::JsonScanner)::String
    if sc.pos > sc.len || sc.bytes[sc.pos] != UInt8('"')
        throw(CertRejectError("Expected '\"' for JSON string"))
    end
    sc.pos += 1
    out = UInt8[]
    while sc.pos <= sc.len
        b = sc.bytes[sc.pos]
        sc.pos += 1
        if b == UInt8('"')
            return String(out)
        elseif b == UInt8('\\')
            if sc.pos > sc.len
                throw(CertRejectError("Unterminated escape in JSON string"))
            end
            e = sc.bytes[sc.pos]
            sc.pos += 1
            if e == UInt8('"') || e == UInt8('\\') || e == UInt8('/')
                push!(out, e)
            elseif e == UInt8('n')
                push!(out, UInt8('\n'))
            elseif e == UInt8('r')
                push!(out, UInt8('\r'))
            elseif e == UInt8('t')
                push!(out, UInt8('\t'))
            elseif e == UInt8('b')
                push!(out, UInt8('\b'))
            elseif e == UInt8('f')
                push!(out, UInt8('\f'))
            elseif e == UInt8('u')
                if sc.pos + 3 > sc.len
                    throw(CertRejectError("Truncated \\u escape"))
                end
                hex = String(sc.bytes[sc.pos:sc.pos+3])
                sc.pos += 4
                cp = tryparse(UInt32, hex; base=16)
                if cp === nothing
                    throw(CertRejectError("Invalid hex in \\u escape"))
                end
                append!(out, codeunits(string(Char(cp))))
            else
                throw(CertRejectError("Invalid JSON escape"))
            end
        elseif b < 0x20
            throw(CertRejectError("Unescaped control byte in JSON string"))
        else
            push!(out, b)
        end
    end
    throw(CertRejectError("Unterminated JSON string"))
end

function parse_json_number!(sc::JsonScanner)::BigInt
    start = sc.pos
    if sc.pos <= sc.len && sc.bytes[sc.pos] == UInt8('-')
        sc.pos += 1
    end
    if sc.pos > sc.len || sc.bytes[sc.pos] < UInt8('0') || sc.bytes[sc.pos] > UInt8('9')
        throw(CertRejectError("Invalid JSON number"))
    end
    if sc.bytes[sc.pos] == UInt8('0')
        sc.pos += 1
        if sc.pos <= sc.len && sc.bytes[sc.pos] >= UInt8('0') && sc.bytes[sc.pos] <= UInt8('9')
            throw(CertRejectError("Leading zero in JSON integer"))
        end
    else
        while sc.pos <= sc.len && sc.bytes[sc.pos] >= UInt8('0') && sc.bytes[sc.pos] <= UInt8('9')
            sc.pos += 1
        end
    end
    if sc.pos <= sc.len
        b = sc.bytes[sc.pos]
        if b == UInt8('.') || b == UInt8('e') || b == UInt8('E')
            throw(CertRejectError("JSON float literal rejected"))
        end
    end
    return parse(BigInt, String(sc.bytes[start:sc.pos-1]))
end

function parse_json_value!(sc::JsonScanner)
    skip_ws!(sc)
    if sc.pos > sc.len
        throw(CertRejectError("Unexpected EOF in JSON"))
    end
    b = sc.bytes[sc.pos]
    if b == UInt8('{')
        sc.pos += 1
        d = Dict{String,Any}()
        skip_ws!(sc)
        if sc.pos <= sc.len && sc.bytes[sc.pos] == UInt8('}')
            sc.pos += 1
            return d
        end
        while true
            skip_ws!(sc)
            k = parse_json_string!(sc)
            if haskey(d, k)
                throw(CertRejectError("Duplicate JSON key rejected: " * k))
            end
            skip_ws!(sc)
            if sc.pos > sc.len || sc.bytes[sc.pos] != UInt8(':')
                throw(CertRejectError("Expected ':' in JSON object"))
            end
            sc.pos += 1
            d[k] = parse_json_value!(sc)
            skip_ws!(sc)
            if sc.pos > sc.len
                throw(CertRejectError("Unterminated JSON object"))
            end
            c = sc.bytes[sc.pos]
            if c == UInt8('}')
                sc.pos += 1
                return d
            elseif c == UInt8(',')
                sc.pos += 1
            else
                throw(CertRejectError("Expected ',' or '}' in JSON object"))
            end
        end
    elseif b == UInt8('[')
        sc.pos += 1
        arr = Any[]
        skip_ws!(sc)
        if sc.pos <= sc.len && sc.bytes[sc.pos] == UInt8(']')
            sc.pos += 1
            return arr
        end
        while true
            push!(arr, parse_json_value!(sc))
            skip_ws!(sc)
            if sc.pos > sc.len
                throw(CertRejectError("Unterminated JSON array"))
            end
            c = sc.bytes[sc.pos]
            if c == UInt8(']')
                sc.pos += 1
                return arr
            elseif c == UInt8(',')
                sc.pos += 1
            else
                throw(CertRejectError("Expected ',' or ']' in JSON array"))
            end
        end
    elseif b == UInt8('"')
        return parse_json_string!(sc)
    elseif b == UInt8('-') || (b >= UInt8('0') && b <= UInt8('9'))
        return parse_json_number!(sc)
    elseif b == UInt8('t') && sc.pos + 3 <= sc.len && String(sc.bytes[sc.pos:sc.pos+3]) == "true"
        sc.pos += 4
        return true
    elseif b == UInt8('f') && sc.pos + 4 <= sc.len && String(sc.bytes[sc.pos:sc.pos+4]) == "false"
        sc.pos += 5
        return false
    elseif b == UInt8('n') && sc.pos + 3 <= sc.len && String(sc.bytes[sc.pos:sc.pos+3]) == "null"
        sc.pos += 4
        return nothing
    else
        throw(CertRejectError("Unexpected JSON token"))
    end
end

function load_strict_json(raw::String)
    bytes = Vector{UInt8}(codeunits(raw))
    sc = JsonScanner(bytes, 1, length(bytes))
    val = parse_json_value!(sc)
    skip_ws!(sc)
    if sc.pos <= sc.len
        throw(CertRejectError("Trailing garbage after JSON root"))
    end
    return val
end

const INT64_MIN_BIG = BigInt(typemin(Int64))
const INT64_MAX_BIG = BigInt(typemax(Int64))
const LIVE_SOTA_C89A_UB = BigInt(301388301229195) // BigInt(10000000000000000)

function parse_exact_int(val, name::String, lo::Int64=typemin(Int64), hi::Int64=typemax(Int64))::Int64
    if !(val isa BigInt) && !(val isa Int64)
        throw(CertRejectError("Field " * name * " must be exact integer"))
    end
    bv = BigInt(val)
    if bv < INT64_MIN_BIG || bv > INT64_MAX_BIG
        throw(CertRejectError("Field " * name * " overflows Int64"))
    end
    iv = Int64(bv)
    if iv < lo || iv > hi
        throw(CertRejectError("Field " * name * " out of range"))
    end
    return iv
end

function parse_exact_rat(val, name::String)::Rational{BigInt}
    if !(val isa String) || isempty(val)
        throw(CertRejectError("Field " * name * " must be rational string"))
    end
    for ch in val
        if ch == '.' || ch == 'e' || ch == 'E' || ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r'
            throw(CertRejectError("Field " * name * " contains forbidden float/whitespace syntax"))
        end
    end
    parts = split(val, '/')
    if length(parts) == 1
        n = tryparse(BigInt, String(parts[1]))
        if n === nothing
            throw(CertRejectError("Invalid integer rational in " * name))
        end
        return n // BigInt(1)
    elseif length(parts) == 2
        n = tryparse(BigInt, String(parts[1]))
        d = tryparse(BigInt, String(parts[2]))
        if n === nothing || d === nothing || d <= 0
            throw(CertRejectError("Invalid fraction in " * name))
        end
        return n // d
    else
        throw(CertRejectError("Malformed rational in " * name))
    end
end

# =====================================================================
# Exact Group Tables & Arbitrary-Precision G-Cayley K4 Numerator Engine
# =====================================================================
function make_group_tables(dims::Vector{Int64})
    q = 1
    for d in dims
        q *= Int(d)
    end
    nd = length(dims)
    coords = Vector{Vector{Int}}(undef, q)
    for idx in 1:q
        c = Vector{Int}(undef, nd)
        tmp = idx - 1
        for k in nd:-1:1
            dk = Int(dims[k])
            c[k] = tmp % dk
            tmp = fld(tmp, dk)
        end
        coords[idx] = c
    end
    to_idx(c::Vector{Int}) = begin
        res = 0
        for k in 1:nd
            res = res * Int(dims[k]) + c[k]
        end
        res + 1
    end
    add_tab = Matrix{Int}(undef, q, q)
    sub_tab = Matrix{Int}(undef, q, q)
    neg_tab = Vector{Int}(undef, q)
    buf_n = Vector{Int}(undef, nd)
    buf_a = Vector{Int}(undef, nd)
    buf_s = Vector{Int}(undef, nd)
    for i in 1:q
        for k in 1:nd
            dk = Int(dims[k])
            buf_n[k] = mod(-coords[i][k], dk)
        end
        neg_tab[i] = to_idx(buf_n)
        for j in 1:q
            for k in 1:nd
                dk = Int(dims[k])
                buf_a[k] = mod(coords[i][k] + coords[j][k], dk)
                buf_s[k] = mod(coords[j][k] - coords[i][k], dk)
            end
            add_tab[i, j] = to_idx(buf_a)
            sub_tab[i, j] = to_idx(buf_s)
        end
    end
    return q, add_tab, sub_tab, neg_tab
end

# Exact convolution using Int128 (provably overflow-free since D <= 2^30 and q <= 1024 => q*D^2 <= 2^70 << 2^127-1)
function conv_exact_i128!(out::Vector{Int128}, u::Vector{Int64}, v::Vector{Int64}, add_tab::Matrix{Int})
    q = length(u)
    fill!(out, Int128(0))
    @inbounds for a in 1:q
        ua = Int128(u[a])
        if ua != 0
            for b in 1:q
                vb = Int128(v[b])
                if vb != 0
                    out[add_tab[a, b]] += ua * vb
                end
            end
        end
    end
    return out
end

function exact_c4_numerator(n::Int, Cc::Matrix{Int64}, W::Vector{Int64}, F_map::Dict{Tuple{Int,Int},Vector{Int64}}, D::Int64, dims::Vector{Int64})::BigInt
    q, add_tab, sub_tab, neg_tab = make_group_tables(dims)
    q_b  = BigInt(q)
    q2_b = q_b * q_b
    q3_b = q2_b * q_b
    q4_b = q2_b * q2_b
    D_b  = BigInt(D)
    D2_b = D_b * D_b
    D3_b = D2_b * D_b

    f_adj = [Int[] for _ in 1:n]
    for (u, v) in keys(F_map)
        push!(f_adj[u], v)
        push!(f_adj[v], u)
    end
    for i in 1:n
        sort!(f_adj[i])
    end

    tris = Tuple{Int,Int,Int}[]
    for u in 1:n
        for v in f_adj[u]
            v <= u && continue
            for w in f_adj[v]
                w <= v && continue
                if Cc[u, w] == 2
                    push!(tris, (u, v, w))
                end
            end
        end
    end

    Wb = [BigInt(W[i]) for i in 1:n]

    function eval_color(is_blue::Bool)::BigInt
        c0 = is_blue ? Int64(1) : Int64(0)
        c1 = is_blue ? Int64(0) : Int64(1)
        qD = BigInt(q) * D_b
        prof = Dict{Tuple{Int,Int},Vector{Int64}}()
        sig  = Matrix{Int64}(undef, n, n)
        sig_b = Matrix{BigInt}(undef, n, n)
        qD64 = Int64(q) * D
        for a in 1:n
            for b in 1:n
                t = Cc[a, b]
                if t == c1
                    sig[a, b] = qD64
                    sig_b[a, b] = qD
                elseif t == c0
                    sig[a, b] = Int64(0)
                    sig_b[a, b] = BigInt(0)
                else
                    p = Vector{Int64}(undef, q)
                    s_acc = Int64(0)
                    if a < b
                        f = F_map[(a, b)]
                        for g in 1:q
                            val = is_blue ? (D - f[g]) : f[g]
                            p[g] = val
                            s_acc += val
                        end
                    else
                        f = F_map[(b, a)]
                        for g in 1:q
                            val = is_blue ? (D - f[neg_tab[g]]) : f[neg_tab[g]]
                            p[g] = val
                            s_acc += val
                        end
                    end
                    prof[(a, b)] = p
                    sig[a, b] = s_acc
                    sig_b[a, b] = BigInt(s_acc)
                end
            end
        end

        # 1. Scalar 4-tuple sum S_sc (scaled by q^2)
        S_sc = BigInt(0)
        if is_blue
            qD2 = qD * qD
            qD3 = qD2 * qD
            qD6 = qD3 * qD3
            for a in 1:n
                Wa = Wb[a]
                Wa2 = Wa * Wa
                Wa3 = Wa2 * Wa
                S_sc += (Wa2 * Wa2) * qD6
                for b in 1:n
                    b == a && continue
                    sab = sig_b[a, b]
                    if sab != 0
                        S_sc += BigInt(4) * Wa3 * Wb[b] * qD3 * (sab * sab * sab)
                    end
                end
            end
            for a in 1:n
                Wa2 = Wb[a] * Wb[a]
                for b in (a + 1):n
                    sab = sig_b[a, b]
                    if sab != 0
                        sab2 = sab * sab
                        S_sc += BigInt(6) * Wa2 * (Wb[b] * Wb[b]) * qD2 * (sab2 * sab2)
                    end
                end
            end
            for a in 1:n
                Wa2 = Wb[a] * Wb[a]
                nbr = Int[b for b in 1:n if b != a && sig[a, b] != 0]
                nn = length(nbr)
                for i1 in 1:nn
                    b = nbr[i1]
                    wb_sab2 = Wb[b] * (sig_b[a, b] * sig_b[a, b])
                    s_c = BigInt(0)
                    for i2 in (i1 + 1):nn
                        c = nbr[i2]
                        sbc = sig_b[b, c]
                        if sbc != 0
                            s_c += Wb[c] * (sig_b[a, c] * sig_b[a, c]) * sbc
                        end
                    end
                    S_sc += BigInt(12) * Wa2 * qD * wb_sab2 * s_c
                end
            end
        end

        # Distinct 4-cliques a < b < c < d using BitVector/UInt64 words + exact BigInt accumulation!
        nw = cld(n, 64)
        mask = zeros(UInt64, nw, n)
        for a in 1:n
            for b in (a + 1):n
                if sig[a, b] != 0
                    widx = ((b - 1) >> 6) + 1
                    mask[widx, a] |= (UInt64(1) << ((b - 1) & 63))
                end
            end
        end

        S_dist = BigInt(0)
        tmp_prod = BigInt(0)
        s_d_acc = BigInt(0)
        t1 = BigInt(0)
        mab = Vector{UInt64}(undef, nw)
        mabc = Vector{UInt64}(undef, nw)
        @inbounds for a in 1:n
            Wa = Wb[a]
            for wb in 1:nw
                mb = mask[wb, a]
                while mb != 0
                    tz = trailing_zeros(mb)
                    b = ((wb - 1) << 6) + tz + 1
                    mb &= mb - UInt64(1)
                    any_ab = UInt64(0)
                    for k in wb:nw
                        v = mask[k, a] & mask[k, b]
                        mab[k] = v
                        any_ab |= v
                    end
                    any_ab == 0 && continue
                    Wab_sab = Wa * Wb[b] * sig_b[a, b]
                    for wc in wb:nw
                        mc = mab[wc]
                        while mc != 0
                            tzc = trailing_zeros(mc)
                            c = ((wc - 1) << 6) + tzc + 1
                            mc &= mc - UInt64(1)
                            any_abc = UInt64(0)
                            for k in wc:nw
                                v = mab[k] & mask[k, c]
                                mabc[k] = v
                                any_abc |= v
                            end
                            any_abc == 0 && continue
                            fac = Wab_sab * Wb[c] * sig_b[a, c] * sig_b[b, c]
                            Base.GMP.MPZ.set_si!(s_d_acc, 0)
                            for wd in wc:nw
                                md = mabc[wd]
                                while md != 0
                                    tzd = trailing_zeros(md)
                                    d = ((wd - 1) << 6) + tzd + 1
                                    md &= md - UInt64(1)
                                    Base.GMP.MPZ.mul!(tmp_prod, Wb[d], sig_b[a, d])
                                    Base.GMP.MPZ.mul!(t1, tmp_prod, sig_b[b, d])
                                    Base.GMP.MPZ.mul!(tmp_prod, t1, sig_b[c, d])
                                    Base.GMP.MPZ.add!(s_d_acc, s_d_acc, tmp_prod)
                                end
                            end
                            Base.GMP.MPZ.mul!(tmp_prod, fac, s_d_acc)
                            Base.GMP.MPZ.add!(S_dist, S_dist, tmp_prod)
                        end
                    end
                end
            end
        end
        S_sc += BigInt(24) * S_dist

        # 2. Exact cyclic corrections * q^2
        corr_q2 = BigInt(0)
        C_buf  = Vector{Int128}(undef, q)
        P1_buf = Vector{Int128}(undef, q)
        P2_buf = Vector{Int128}(undef, q)
        rev_buf = Vector{Int64}(undef, q)

        if is_blue
            for (a, b) in keys(F_map)
                p = prof[(a, b)]
                for g in 1:q
                    rev_buf[g] = p[neg_tab[g]]
                end
                conv_exact_i128!(C_buf, p, rev_buf, add_tab)
                sumC2 = BigInt(0)
                for y in 1:q
                    cy = BigInt(C_buf[y])
                    sumC2 += cy * cy
                end
                s2 = sig_b[a, b] * sig_b[a, b]
                corr_q2 += BigInt(6) * (Wb[a] * Wb[a]) * (Wb[b] * Wb[b]) * D2_b * (q3_b * sumC2 - q2_b * (s2 * s2))
            end

            for a in 1:n
                nbrs = f_adj[a]
                nn = length(nbrs)
                Wa2 = Wb[a] * Wb[a]
                for i1 in 1:nn
                    b = nbrs[i1]
                    pba = prof[(b, a)]
                    sab2 = sig_b[a, b] * sig_b[a, b]
                    for i2 in (i1 + 1):nn
                        c = nbrs[i2]
                        tbc = Cc[b, c]
                        tbc == 1 && continue
                        conv_exact_i128!(P1_buf, pba, prof[(a, c)], add_tab)
                        sac2 = sig_b[a, c] * sig_b[a, c]
                        if tbc == 0
                            sumP2 = BigInt(0)
                            for y in 1:q
                                py = BigInt(P1_buf[y])
                                sumP2 += py * py
                            end
                            ex_q2 = q3_b * D2_b * sumP2
                            sc_q2 = q2_b * D2_b * sab2 * sac2
                        else
                            pbc = prof[(b, c)]
                            sumBP2 = BigInt(0)
                            for y in 1:q
                                py = BigInt(P1_buf[y])
                                sumBP2 += BigInt(pbc[y]) * py * py
                            end
                            ex_q2 = q3_b * D_b * sumBP2
                            sc_q2 = q_b * D_b * sab2 * sac2 * sig_b[b, c]
                        end
                        corr_q2 += BigInt(12) * Wa2 * Wb[b] * Wb[c] * (ex_q2 - sc_q2)
                    end
                end
            end
        end

        tri_T = Dict{Tuple{Int,Int,Int},BigInt}()
        for (u, v, w) in tris
            conv_exact_i128!(P1_buf, prof[(u, v)], prof[(v, w)], add_tab)
            puw = prof[(u, w)]
            acc = BigInt(0)
            for x in 1:q
                acc += BigInt(puw[x]) * BigInt(P1_buf[x])
            end
            tri_T[(u, v, w)] = acc
        end

        seen_4 = Set{NTuple{4,Int}}()
        for (u, v, w) in tris
            for z in 1:n
                (z == u || z == v || z == w) && continue
                (Cc[u, z] == c0 || Cc[v, z] == c0 || Cc[w, z] == c0) && continue
                qv = sort([u, v, w, z])
                push!(seen_4, (qv[1], qv[2], qv[3], qv[4]))
            end
        end
        for u in 1:n
            for w in (u + 1):n
                Cc[u, w] == c0 && continue
                common = Int[x for x in f_adj[u] if Cc[w, x] == 2]
                nc = length(common)
                for i1 in 1:nc
                    v = common[i1]
                    for i2 in (i1 + 1):nc
                        z = common[i2]
                        Cc[v, z] == c0 && continue
                        qv = sort([u, v, w, z])
                        push!(seen_4, (qv[1], qv[2], qv[3], qv[4]))
                    end
                end
            end
        end

        for quad in seen_4
            a, b, c, d = quad
            verts = (a, b, c, d)
            f_edges = Tuple{Int,Int}[]
            deg = zeros(Int, 4)
            for i in 1:4
                for j in (i + 1):4
                    if Cc[verts[i], verts[j]] == 2
                        push!(f_edges, (verts[i], verts[j]))
                        deg[i] += 1
                        deg[j] += 1
                    end
                end
            end
            ne = length(f_edges)
            w_prod = BigInt(24) * Wb[a] * Wb[b] * Wb[c] * Wb[d]
            sc_q2 = sig_b[a, b] * sig_b[a, c] * sig_b[a, d] * sig_b[b, c] * sig_b[b, d] * sig_b[c, d]
            ex_q2 = BigInt(0)
            if ne == 3
                tv = Int[verts[i] for i in 1:4 if deg[i] == 2]
                ex_q2 = q4_b * D3_b * tri_T[(tv[1], tv[2], tv[3])]
            elseif ne == 4
                if maximum(deg) == 3
                    tv = Int[verts[i] for i in 1:4 if deg[i] >= 2]
                    leaf_v = verts[findfirst(==(1), deg)]
                    att_v  = verts[findfirst(==(3), deg)]
                    ex_q2 = q3_b * D2_b * tri_T[(tv[1], tv[2], tv[3])] * sig_b[att_v, leaf_v]
                else
                    v0 = verts[1]
                    nbr0 = Int[]
                    for (x, y) in f_edges
                        if x == v0
                            push!(nbr0, y)
                        elseif y == v0
                            push!(nbr0, x)
                        end
                    end
                    v1, v3 = nbr0[1], nbr0[2]
                    v2 = verts[findfirst(x -> x != v0 && x != v1 && x != v3, verts)]
                    conv_exact_i128!(P1_buf, prof[(v0, v1)], prof[(v1, v2)], add_tab)
                    conv_exact_i128!(P2_buf, prof[(v0, v3)], prof[(v3, v2)], add_tab)
                    dot = BigInt(0)
                    for y in 1:q
                        dot += BigInt(P1_buf[y]) * BigInt(P2_buf[y])
                    end
                    ex_q2 = q3_b * D2_b * dot
                end
            elseif ne == 5
                mu, mz = 0, 0
                for i in 1:4
                    for j in (i + 1):4
                        if Cc[verts[i], verts[j]] != 2
                            mu, mz = verts[i], verts[j]
                        end
                    end
                end
                vw = Int[x for x in verts if x != mu && x != mz]
                v, w = vw[1], vw[2]
                conv_exact_i128!(P1_buf, prof[(v, mu)], prof[(mu, w)], add_tab)
                conv_exact_i128!(P2_buf, prof[(v, mz)], prof[(mz, w)], add_tab)
                pvw = prof[(v, w)]
                dot = BigInt(0)
                for y in 1:q
                    dot += BigInt(pvw[y]) * BigInt(P1_buf[y]) * BigInt(P2_buf[y])
                end
                ex_q2 = q3_b * D_b * dot
            elseif ne == 6
                pab = prof[(a, b)]; pac = prof[(a, c)]; pad = prof[(a, d)]
                pbc = prof[(b, c)]; pbd = prof[(b, d)]; pcd = prof[(c, d)]
                s_k4 = BigInt(0)
                # Inner products <= D^3 <= 2^90, sum of q <= 1024 terms <= 2^100 << 2^127-1 (provably overflow-free in Int128!)
                @inbounds for gb in 1:q
                    vab = Int128(pab[gb])
                    vab == 0 && continue
                    for gc in 1:q
                        v2 = vab * Int128(pac[gc]) * Int128(pbc[sub_tab[gb, gc]])
                        v2 == 0 && continue
                        sd = Int128(0)
                        for gd in 1:q
                            sd += Int128(pad[gd]) * Int128(pbd[sub_tab[gb, gd]]) * Int128(pcd[sub_tab[gc, gd]])
                        end
                        s_k4 += BigInt(v2) * BigInt(sd)
                    end
                end
                ex_q2 = q3_b * s_k4
            else
                throw(CertRejectError("Internal topology error"))
            end
            corr_q2 += w_prod * (ex_q2 - sc_q2)
        end

        tot_q2 = S_sc + corr_q2
        if mod(tot_q2, q2_b) != 0
            throw(CertRejectError("Exact q^2 divisibility check failed"))
        end
        return fld(tot_q2, q2_b)
    end

    return eval_color(false) + eval_color(true)
end

function run_bruteforce_equivalence_selftest()
    n_t = 8
    dims_t = Int64[3, 2]
    q_t, _, sub_t, neg_t = make_group_tables(dims_t)
    D_t = Int64(7)
    W_t = Int64[1, 3, 2, 4, 1, 2, 3, 2]
    Cc_t = Int64[
        0 2 2 2 2 1 0 2;
        2 0 2 2 0 2 1 0;
        2 2 0 2 2 0 2 1;
        2 2 2 0 1 2 2 2;
        2 0 2 1 0 2 0 2;
        1 2 0 2 2 0 2 1;
        0 1 2 2 0 2 0 2;
        2 0 1 2 2 1 2 0
    ]
    F_t = Dict{Tuple{Int,Int},Vector{Int64}}()
    state = Int64(1234567)
    for i in 1:n_t
        for j in (i + 1):n_t
            if Cc_t[i, j] == 2
                vec = Vector{Int64}(undef, q_t)
                for g in 1:q_t
                    state = (state * Int64(1103515245) + Int64(12345)) & Int64(0x7FFFFFFF)
                    vec[g] = mod(state, D_t + Int64(1))
                end
                F_t[(i, j)] = vec
            end
        end
    end
    m_t = n_t * q_t
    R_mat = Matrix{Int64}(undef, m_t, m_t)
    B_mat = Matrix{Int64}(undef, m_t, m_t)
    w_full = [W_t[fld(i - 1, q_t) + 1] for i in 1:m_t]
    for a in 1:n_t
        for b in 1:n_t
            t = Cc_t[a, b]
            for ga in 1:q_t
                for gb in 1:q_t
                    val = if t == 0
                        Int64(0)
                    elseif t == 1
                        D_t
                    elseif a < b
                        F_t[(a, b)][sub_t[ga, gb]]
                    else
                        F_t[(b, a)][neg_t[sub_t[ga, gb]]]
                    end
                    R_mat[(a - 1) * q_t + ga, (b - 1) * q_t + gb] = val
                    B_mat[(a - 1) * q_t + ga, (b - 1) * q_t + gb] = D_t - val
                end
            end
        end
    end
    function bf_color(M::Matrix{Int64})::BigInt
        tot = BigInt(0)
        v = Vector{Int64}(undef, m_t)
        for i in 1:m_t
            wi = BigInt(w_full[i])
            for j in 1:m_t
                v[j] = w_full[j] * M[i, j]
            end
            for j in 1:m_t
                vj = v[j]
                vj == 0 && continue
                for k in 1:m_t
                    vk = v[k]
                    mjk = M[j, k]
                    (vk == 0 || mjk == 0) && continue
                    c = BigInt(vj) * BigInt(vk) * BigInt(mjk)
                    s = BigInt(0)
                    for l in 1:m_t
                        s += BigInt(v[l]) * BigInt(M[j, l]) * BigInt(M[k, l])
                    end
                    tot += wi * c * s
                end
            end
        end
        return tot
    end
    N_bf = bf_color(R_mat) + bf_color(B_mat)
    N_fast = exact_c4_numerator(n_t, Cc_t, W_t, F_t, D_t, dims_t)
    if N_bf != N_fast
        throw(CertRejectError("Brute-force equivalence self-test failed"))
    end
end

function fmt_rat_dp(f::Rational{BigInt}, dp::Int=16)::String
    scale = BigInt(10) ^ dp
    scaled = fld(numerator(f) * scale, denominator(f))
    whole = fld(scaled, scale)
    rem = scaled - whole * scale
    return string(whole) * "." * lpad(string(rem), dp, '0')
end

function verify_cert(cert)::Dict{String,Any}
    if !(cert isa Dict{String,Any})
        throw(CertRejectError("Root JSON must be an object"))
    end
    if get(cert, "schema_version", nothing) != "hunter_eta_c89a_ub_v1"
        throw(CertRejectError("Invalid schema_version"))
    end
    if get(cert, "constant_id", nothing) != "C_89a" || get(cert, "side", nothing) != "upper_bound"
        throw(CertRejectError("Invalid constant_id or side"))
    end

    claimed_ub = parse_exact_rat(get(cert, "claimed_upper_bound", nothing), "claimed_upper_bound")
    claimed_c4 = parse_exact_rat(get(cert, "claimed_c4_exact", nothing), "claimed_c4_exact")
    zero_r = BigInt(0) // BigInt(1)
    if !(zero_r < claimed_c4 < claimed_ub < LIVE_SOTA_C89A_UB)
        throw(CertRejectError("Must satisfy 0 < claimed_c4_exact < claimed_upper_bound < LIVE_SOTA_C89A_UB"))
    end

    n64 = parse_exact_int(get(cert, "n_coarse", nothing), "n_coarse", Int64(4), Int64(2048))
    n = Int(n64)
    # Enforce D <= 2^30 so Int128 inner products (<= q*D^3 <= 2^100 < 2^127-1) are mathematically overflow-free!
    D = parse_exact_int(get(cert, "edge_probability_denominator", nothing), "edge_probability_denominator", Int64(1), Int64(1) << 30)

    dims_raw = get(cert, "group_dims", nothing)
    if !(dims_raw isa Vector{Any}) || isempty(dims_raw) || length(dims_raw) > 8
        throw(CertRejectError("group_dims must be non-empty list of length 1..8"))
    end
    dims = Int64[parse_exact_int(d, "group_dims", Int64(2), Int64(1024)) for d in dims_raw]
    q = Int64(1)
    for d in dims
        q *= d
        if q > Int64(1024)
            throw(CertRejectError("Group order exceeds 1024"))
        end
    end

    W_raw = get(cert, "coarse_weights", nothing)
    if !(W_raw isa Vector{Any}) || length(W_raw) != n
        throw(CertRejectError("coarse_weights length mismatch"))
    end
    W = Int64[parse_exact_int(w, "coarse_weights", Int64(1), Int64(1) << 40) for w in W_raw]
    W_sum = sum(BigInt(w) for w in W)

    Cc_raw = get(cert, "coarse_matrix", nothing)
    if !(Cc_raw isa Vector{Any}) || length(Cc_raw) != n
        throw(CertRejectError("coarse_matrix row count mismatch"))
    end
    Cc = Matrix{Int64}(undef, n, n)
    for a in 1:n
        row = Cc_raw[a]
        if !(row isa Vector{Any}) || length(row) != n
            throw(CertRejectError("coarse_matrix row length mismatch"))
        end
        for b in 1:n
            Cc[a, b] = parse_exact_int(row[b], "coarse_matrix", Int64(0), Int64(2))
        end
    end

    expected_edges = Set{Tuple{Int,Int}}()
    for a in 1:n
        if Cc[a, a] != 0
            throw(CertRejectError("coarse_matrix diagonal must be 0"))
        end
        for b in (a + 1):n
            if Cc[a, b] != Cc[b, a]
                throw(CertRejectError("coarse_matrix asymmetric"))
            end
            if Cc[a, b] == 2
                push!(expected_edges, (a, b))
            end
        end
    end

    fe_raw = get(cert, "frac_edges", nothing)
    if !(fe_raw isa Vector{Any}) || length(fe_raw) != length(expected_edges)
        throw(CertRejectError("frac_edges count mismatch"))
    end
    F_map = Dict{Tuple{Int,Int},Vector{Int64}}()
    for entry in fe_raw
        if !(entry isa Vector{Any}) || length(entry) != 2 + Int(q)
            throw(CertRejectError("frac_edges entry length mismatch"))
        end
        u0 = parse_exact_int(entry[1], "frac_edges.u", Int64(0), Int64(n - 1))
        v0 = parse_exact_int(entry[2], "frac_edges.v", u0 + Int64(1), Int64(n - 1))
        pair = (Int(u0) + 1, Int(v0) + 1)
        if !(pair in expected_edges) || haskey(F_map, pair)
            throw(CertRejectError("Invalid or duplicate frac edge"))
        end
        vec = Vector{Int64}(undef, Int(q))
        for g in 1:Int(q)
            vec[g] = parse_exact_int(entry[2 + g], "frac_edges.val", Int64(0), D)
        end
        F_map[pair] = vec
    end
    if length(F_map) != length(expected_edges)
        throw(CertRejectError("Missing fractional edge"))
    end

    N_tot = exact_c4_numerator(n, Cc, W, F_map, D, dims)
    denom = ((BigInt(q) * W_sum) ^ 4) * (BigInt(D) ^ 6)
    c4_exact = N_tot // denom
    if c4_exact != claimed_c4
        throw(CertRejectError("Computed exact c4 does not match claimed_c4_exact"))
    end
    if !(c4_exact < claimed_ub < LIVE_SOTA_C89A_UB)
        throw(CertRejectError("Computed exact c4 fails strict bound hierarchy"))
    end

    return Dict{String,Any}(
        "status" => "CERTIFIED_PASS",
        "total_blocks" => n * Int(q),
        "n_coarse" => n,
        "group_order" => Int(q),
        "n_frac_edges" => length(F_map),
        "D" => D,
        "claimed_upper_bound" => string(numerator(claimed_ub)) * "/" * string(denominator(claimed_ub)),
        "exact_c4_16dp" => fmt_rat_dp(c4_exact, 16),
        "live_sota_beaten" => string(numerator(LIVE_SOTA_C89A_UB)) * "/" * string(denominator(LIVE_SOTA_C89A_UB)),
    )
end

function run_negative_controls(valid_cert::Dict{String,Any})::Int
    tests = Tuple{String,Function}[
        ("NC01_dup_key_root", () -> verify_cert(load_strict_json("{\"a\": 1, \"a\": 2}"))),
        ("NC02_dup_key_nested", () -> verify_cert(load_strict_json("{\"live_record_beaten\": {\"a\": 1, \"a\": 2}}"))),
        ("NC03_float_json", () -> verify_cert(load_strict_json("{\"x\": 0.0301388}"))),
        ("NC04_sci_float_json", () -> verify_cert(load_strict_json("{\"x\": 1E-5}"))),
        ("NC05_nan_json", () -> verify_cert(load_strict_json("{\"x\": NaN}"))),
        ("NC06_int64_overflow", function()
            c = deepcopy(valid_cert)
            c["edge_probability_denominator"] = BigInt(1) << 63
            verify_cert(c)
        end),
        ("NC07_asymmetric_Cc", function()
            c = deepcopy(valid_cert)
            c["coarse_matrix"][1][2] = mod(c["coarse_matrix"][1][2] + BigInt(1), BigInt(3))
            verify_cert(c)
        end),
        ("NC08_nonzero_diag_Cc", function()
            c = deepcopy(valid_cert)
            c["coarse_matrix"][1][1] = BigInt(1)
            verify_cert(c)
        end),
        ("NC09_prob_gt_D", function()
            c = deepcopy(valid_cert)
            c["frac_edges"][1][3] = c["edge_probability_denominator"] + BigInt(1)
            verify_cert(c)
        end),
        ("NC10_zero_weight", function()
            c = deepcopy(valid_cert)
            c["coarse_weights"][1] = BigInt(0)
            verify_cert(c)
        end),
        ("NC11_missing_frac_edge", function()
            c = deepcopy(valid_cert)
            pop!(c["frac_edges"])
            verify_cert(c)
        end),
        ("NC12_forged_bound_below_exact", function()
            c = deepcopy(valid_cert)
            ex = parse_exact_rat(c["claimed_c4_exact"], "ex")
            fub = ex - (BigInt(1) // (BigInt(10) ^ 16))
            fc4 = fub - (BigInt(1) // (BigInt(10) ^ 17))
            c["claimed_upper_bound"] = string(numerator(fub)) * "/" * string(denominator(fub))
            c["claimed_c4_exact"] = string(numerator(fc4)) * "/" * string(denominator(fc4))
            verify_cert(c)
        end),
        ("NC13_single_entry_1ulp_tamper", function()
            c = deepcopy(valid_cert)
            v0 = c["frac_edges"][1][3]
            c["frac_edges"][1][3] = v0 > 0 ? (v0 - BigInt(1)) : (v0 + BigInt(1))
            verify_cert(c)
        end),
    ]
    passed = 0
    for (name, fn) in tests
        rejected = false
        try
            fn()
        catch e
            if e isa CertRejectError
                rejected = true
            else
                rethrow(e)
            end
        end
        if !rejected
            throw(CertRejectError("Negative control failed to reject: " * name))
        end
        passed += 1
    end
    return passed
end

function main()
    t0 = Base.time_ns()
    run_bruteforce_equivalence_selftest()
    t_st_ms = div(Base.time_ns() - t0, UInt64(1000000))

    t1 = Base.time_ns()
    cert_path = length(ARGS) >= 1 && !startswith(ARGS[1], "--") ? ARGS[1] : joinpath(@__DIR__, "c89a_ub_cert.json")
    run_ncs = !("--no-nc" in ARGS)
    raw = read(cert_path, String)
    cert = load_strict_json(raw)
    res = verify_cert(cert)
    t_cert_ms = div(Base.time_ns() - t1, UInt64(1000000))
    println("{")
    println("  \"status\": \"", res["status"], "\",")
    println("  \"total_blocks\": ", res["total_blocks"], ",")
    println("  \"n_coarse\": ", res["n_coarse"], ",")
    println("  \"group_order\": ", res["group_order"], ",")
    println("  \"n_frac_edges\": ", res["n_frac_edges"], ",")
    println("  \"D\": ", res["D"], ",")
    println("  \"claimed_upper_bound\": \"", res["claimed_upper_bound"], "\",")
    println("  \"exact_c4_16dp\": \"", res["exact_c4_16dp"], "\",")
    println("  \"live_sota_beaten\": \"", res["live_sota_beaten"], "\",")
    println("  \"bruteforce_selftest\": \"EXACT_0_DIFF_PASS\",")
    println("  \"selftest_ms\": ", t_st_ms, ",")
    println("  \"cert_verify_ms\": ", t_cert_ms, run_ncs ? "," : "")
    if run_ncs
        t2 = Base.time_ns()
        n_nc = run_negative_controls(cert)
        t_nc_ms = div(Base.time_ns() - t2, UInt64(1000000))
        println("  \"negative_controls_rejected\": \"", n_nc, "/", n_nc, "\",")
        println("  \"nc_ms\": ", t_nc_ms)
    end
    println("}")
end

try
    main()
catch e
    if e isa CertRejectError
        println(stderr, "REJECTED: ", e.msg)
        exit(1)
    else
        rethrow(e)
    end
end
