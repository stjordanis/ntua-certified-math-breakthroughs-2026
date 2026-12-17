#!/usr/bin/env julia
# Engine 2 Independent Zero-Float Pure-Stdlib Julia Verifier for C_96a Upper Bound (WR #51):
#   Caccetta-Haggkvist Directed Triangle Threshold C_96a < 33839/100000 = 0.338390.
#
# Strict Referee-#12B Compliance:
#   - Pure Julia stdlib ONLY (SHA); ZERO third-party packages.
#   - Zero assertion macros, zero floating-point literals, zero IEEE binary float calls anywhere!
#   - Strict zero-float recursive-descent JSON parser forbidding any '.'/'e'/'E' numeric tokens.
#   - Independently re-enumerates all 6,583 C3-free F_6 graphs and all rooted bases, verifying
#     exact canonical bijections against f6_basis_graphs.json.
#   - Verifies all 43 PSD blocks (L_int[i][i] >= 1, Q_int = L_int*L_int^T, exact Rational{BigInt}
#     LDL^T & Sylvester minors > 0), all 242 CKLS AM-GM cones (4*p*w >= mu^2), unique indices,
#     exact schema keys, CKLS premise beta >= 1077/1250, and 3 adversarial out-regular graphons.
#   - Independently recomputes all F_5 & F_6 flag products from scratch in exact BigInt (scale 720)
#     and certifies F(c*, H_h) < 0, F'(c*, H_h) <= 0 for ALL 6,583 graphs H_h in F_6.
#   - 7 built-in end-to-end forged negative controls (all rejected).

using SHA

struct CertError <: Exception
    msg::String
end

function req(cond::Bool, msg::String)
    if !cond
        throw(CertError("VERIFICATION_FAILED: " * msg))
    end
end

# ---------------------------------------------------------------------------
# Strict Zero-Float Recursive-Descent JSON Parser
# ---------------------------------------------------------------------------
mutable struct JParser
    s::Vector{UInt8}
    pos::Int
    n::Int
end

function skip_ws!(p::JParser)
    while p.pos <= p.n
        c = p.s[p.pos]
        if c == 0x20 || c == 0x09 || c == 0x0a || c == 0x0d
            p.pos += 1
        else
            break
        end
    end
end

function parse_str!(p::JParser)::String
    req(p.pos <= p.n && p.s[p.pos] == 0x22, "expected '\"'")
    p.pos += 1
    buf = UInt8[]
    while p.pos <= p.n
        c = p.s[p.pos]
        if c == 0x22
            p.pos += 1
            return String(buf)
        elseif c == 0x5c
            p.pos += 1
            req(p.pos <= p.n, "unterminated escape")
            e = p.s[p.pos]; p.pos += 1
            if e == 0x22 || e == 0x5c || e == 0x2f; push!(buf, e)
            elseif e == 0x6e; push!(buf, 0x0a)
            elseif e == 0x72; push!(buf, 0x0d)
            elseif e == 0x74; push!(buf, 0x09)
            else throw(CertError("unsupported escape"))
            end
        else
            push!(buf, c); p.pos += 1
        end
    end
    throw(CertError("unterminated string"))
end

function parse_int_only!(p::JParser)::BigInt
    start = p.pos
    if p.pos <= p.n && p.s[p.pos] == 0x2d
        p.pos += 1
    end
    req(p.pos <= p.n && p.s[p.pos] >= 0x30 && p.s[p.pos] <= 0x39, "bad int")
    while p.pos <= p.n && p.s[p.pos] >= 0x30 && p.s[p.pos] <= 0x39
        p.pos += 1
    end
    if p.pos <= p.n && (p.s[p.pos] == 0x2e || p.s[p.pos] == 0x65 || p.s[p.pos] == 0x45)
        throw(CertError("VERIFICATION_FAILED: JSON float forbidden"))
    end
    return parse(BigInt, String(p.s[start:p.pos-1]))
end

function parse_val!(p::JParser)
    skip_ws!(p)
    req(p.pos <= p.n, "EOF")
    c = p.s[p.pos]
    if c == 0x7b
        p.pos += 1
        d = Dict{String,Any}()
        skip_ws!(p)
        if p.pos <= p.n && p.s[p.pos] == 0x7d; p.pos += 1; return d; end
        while true
            skip_ws!(p); k = parse_str!(p); skip_ws!(p)
            req(p.pos <= p.n && p.s[p.pos] == 0x3a, "expected ':'")
            p.pos += 1; v = parse_val!(p)
            req(!haskey(d, k), "duplicate key: " * k)
            d[k] = v; skip_ws!(p); req(p.pos <= p.n, "EOF obj")
            if p.s[p.pos] == 0x2c; p.pos += 1
            elseif p.s[p.pos] == 0x7d; p.pos += 1; return d
            else throw(CertError("expected ',' or '}'"))
            end
        end
    elseif c == 0x5b
        p.pos += 1
        arr = Any[]
        skip_ws!(p)
        if p.pos <= p.n && p.s[p.pos] == 0x5d; p.pos += 1; return arr; end
        while true
            push!(arr, parse_val!(p)); skip_ws!(p); req(p.pos <= p.n, "EOF arr")
            if p.s[p.pos] == 0x2c; p.pos += 1
            elseif p.s[p.pos] == 0x5d; p.pos += 1; return arr
            else throw(CertError("expected ',' or ']'"))
            end
        end
    elseif c == 0x22; return parse_str!(p)
    elseif c == 0x2d || (c >= 0x30 && c <= 0x39); return parse_int_only!(p)
    elseif c == 0x74; req(p.pos+3 <= p.n && String(p.s[p.pos:p.pos+3]) == "true", "bad true"); p.pos += 4; return true
    elseif c == 0x66; req(p.pos+4 <= p.n && String(p.s[p.pos:p.pos+4]) == "false", "bad false"); p.pos += 5; return false
    elseif c == 0x6e; req(p.pos+3 <= p.n && String(p.s[p.pos:p.pos+3]) == "null", "bad null"); p.pos += 4; return nothing
    else throw(CertError("bad json char"))
    end
end

function parse_json_strict(bytes::Vector{UInt8})
    p = JParser(bytes, 1, length(bytes))
    val = parse_val!(p)
    skip_ws!(p)
    req(p.pos > p.n, "trailing garbage")
    return val
end

function format_dec(f::Rational{BigInt}, digits::Int)::String
    neg = f < 0
    fa = neg ? -f : f
    sc = BigInt(10)^digits
    v = fld(numerator(fa) * sc, denominator(fa))
    ip = fld(v, sc)
    fp = mod(v, sc)
    return (neg ? "-" : "+") * string(ip) * "." * lpad(string(fp), digits, '0')
end

# ---------------------------------------------------------------------------
# Oriented Graph & Flag Algebra Primitives (0-based bitmasks in Int)
# ---------------------------------------------------------------------------
function edges_to_adj(n::Int, edges::Vector{Any})::Vector{Int}
    adj = zeros(Int, n)
    for e in edges
        u = Int(e[1]::BigInt) + 1
        v = Int(e[2]::BigInt) + 1
        req(1 <= u <= n && 1 <= v <= n && u != v, "bad edge")
        req(((adj[v] >> (u - 1)) & 1) == 0, "2-cycle found")
        adj[u] |= (1 << (v - 1))
    end
    for i in 1:n
        oi = adj[i]
        for j in 1:n
            if ((oi >> (j - 1)) & 1) != 0
                oj = adj[j]
                for k in 1:n
                    if ((oj >> (k - 1)) & 1) != 0 && ((adj[k] >> (i - 1)) & 1) != 0
                        error("VERIFICATION_FAILED: directed C3 found")
                    end
                end
            end
        end
    end
    return adj
end

function gen_perms(v::Vector{Int})::Vector{Vector{Int}}
    n = length(v)
    if n <= 1
        return [copy(v)]
    end
    out = Vector{Int}[]
    for i in 1:n
        rest = Int[v[j] for j in 1:n if j != i]
        for sub in gen_perms(rest)
            push!(out, vcat([v[i]], sub))
        end
    end
    return out
end

const PERMS_BY_LEN = Dict{Int,Vector{Vector{Int}}}(
    0 => [Int[]],
    1 => [[1]],
    2 => gen_perms([1,2]),
    3 => gen_perms([1,2,3]),
    4 => gen_perms([1,2,3,4]),
    5 => gen_perms([1,2,3,4,5]),
)

function canon_flag(n::Int, k::Int, adj::Vector{Int})::Int64
    m = n - k
    best = typemax(Int64)
    if m <= 4
        for perm in PERMS_BY_LEN[m]
            code = Int64(0)
            for a in 1:n
                pa = a <= k ? a : (k + perm[a - k])
                opa = adj[pa]
                for b in (a + 1):n
                    pb = b <= k ? b : (k + perm[b - k])
                    val = (((opa >> (pb - 1)) & 1) != 0) ? 1 : ((((adj[pb] >> (pa - 1)) & 1) != 0) ? 2 : 0)
                    code = code * 3 + val
                end
            end
            if code < best; best = code; end
        end
        return best
    end
    # m >= 5 (only n=6, k=0)
    keys_arr = Tuple{Tuple{Int,Int,Int},Int}[]
    for i in (k + 1):n
        od = count_ones(adj[i])
        ind = 0
        for j in 1:n
            if ((adj[j] >> (i - 1)) & 1) != 0; ind += 1; end
        end
        rrel = 0
        for r in 1:k
            v = (((adj[r] >> (i - 1)) & 1) != 0) ? 1 : ((((adj[i] >> (r - 1)) & 1) != 0) ? 2 : 0)
            rrel = rrel * 3 + v
        end
        push!(keys_arr, ((rrel, od, ind), i))
    end
    sort!(keys_arr, by = x -> x[1])
    groups = Vector{Int}[]
    idx = 1
    while idx <= length(keys_arr)
        grp = Int[keys_arr[idx][2]]
        j = idx + 1
        while j <= length(keys_arr) && keys_arr[j][1] == keys_arr[idx][1]
            push!(grp, keys_arr[j][2]); j += 1
        end
        push!(groups, grp)
        idx = j
    end
    # Cartesian product of permutations of groups
    gperms = [gen_perms(g) for g in groups]
    p = Vector{Int}(undef, n)
    for r in 1:k; p[r] = r; end
    function rec(gi::Int, offset::Int)
        if gi > length(gperms)
            code = Int64(0)
            for a in 1:n
                pa = p[a]; opa = adj[pa]
                for b in (a + 1):n
                    pb = p[b]
                    val = (((opa >> (pb - 1)) & 1) != 0) ? 1 : ((((adj[pb] >> (pa - 1)) & 1) != 0) ? 2 : 0)
                    code = code * 3 + val
                end
            end
            if code < best; best = code; end
            return
        end
        for gp in gperms[gi]
            for (t, v) in enumerate(gp); p[offset + t] = v; end
            rec(gi + 1, offset + length(gp))
        end
    end
    rec(1, k)
    return best
end

@inline function induce2(adj::Vector{Int}, v1::Int, v2::Int)::Vector{Int}
    r1 = (((adj[v1] >> (v2 - 1)) & 1) != 0) ? 2 : 0
    r2 = (((adj[v2] >> (v1 - 1)) & 1) != 0) ? 1 : 0
    return Int[r1, r2]
end

@inline function induce_vec(adj::Vector{Int}, vs::NTuple{N,Int})::Vector{Int} where N
    res = zeros(Int, N)
    @inbounds for i in 1:N
        vi = adj[vs[i]]
        m = 0
        for j in 1:N
            if ((vi >> (vs[j] - 1)) & 1) != 0
                m |= (1 << (j - 1))
            end
        end
        res[i] = m
    end
    return res
end

function check_exact_keys(d::Dict{String,Any}, expected::Vector{String}, label::String)
    got = Set{String}(keys(d))
    exp_s = Set{String}(expected)
    missing_k = setdiff(exp_s, got)
    extra_k = setdiff(got, exp_s)
    req(isempty(missing_k), label * ": missing keys " * string(sort(collect(missing_k))))
    req(isempty(extra_k), label * ": unexpected extra keys " * string(sort(collect(extra_k))))
    return nothing
end

function enumerate_flags_inductive(n::Int, k::Int, sig::Vector{Int})::Set{Int64}
    cur = Vector{Int}[copy(sig)]
    for cur_n in k:(n - 1)
        nxt_map = Dict{Int64,Vector{Int}}()
        for g in cur
            adj = copy(g); push!(adj, 0)
            function bt(v::Int)
                if v > cur_n
                    c = canon_flag(cur_n + 1, k, adj)
                    if !haskey(nxt_map, c)
                        nxt_map[c] = copy(adj)
                    end
                    return
                end
                bt(v + 1)
                # Try edge v -> (cur_n + 1): creates C3 iff exists w with (cur_n+1)->w and w->v
                ok1 = true
                an = adj[cur_n + 1]
                for w in 1:cur_n
                    if ((an >> (w - 1)) & 1) != 0 && ((adj[w] >> (v - 1)) & 1) != 0
                        ok1 = false; break
                    end
                end
                if ok1
                    adj[v] |= (1 << cur_n)
                    bt(v + 1)
                    adj[v] ⊻= (1 << cur_n)
                end
                # Try edge (cur_n + 1) -> v: creates C3 iff exists w with v->w and w->(cur_n+1)
                ok2 = true
                ov = adj[v]
                for w in 1:cur_n
                    if ((ov >> (w - 1)) & 1) != 0 && ((adj[w] >> cur_n) & 1) != 0
                        ok2 = false; break
                    end
                end
                if ok2
                    adj[cur_n + 1] |= (1 << (v - 1))
                    bt(v + 1)
                    adj[cur_n + 1] ⊻= (1 << (v - 1))
                end
            end
            bt(1)
        end
        cur = collect(values(nxt_map))
    end
    return Set{Int64}(canon_flag(n, k, a) for a in cur)
end

function check_unique_map(n::Int, k::Int, sig::Vector{Int}, reps::Vector{Vector{Int}}, label::String)::Dict{Int64,Int}
    expected = enumerate_flags_inductive(n, k, sig)
    mp = Dict{Int64,Int}()
    for (idx, adj) in enumerate(reps)
        for i in 1:k, j in 1:k
            req(((adj[i] >> (j - 1)) & 1) == ((sig[i] >> (j - 1)) & 1), label * " root mismatch")
        end
        c = canon_flag(n, k, adj)
        req(!haskey(mp, c), label * " duplicate flag")
        mp[c] = idx
    end
    req(Set{Int64}(keys(mp)) == expected, label * " canonical basis bijection mismatch")
    return mp
end

function comb_with_rep(n::Int, k::Int)
    out = Vector{Vector{Int}}()
    cur = Vector{Int}(undef, k)
    function rec(pos::Int, start::Int)
        if pos > k; push!(out, copy(cur)); return; end
        for v in start:n
            cur[pos] = v
            rec(pos + 1, v)
        end
    end
    rec(1, 1)
    return out
end

function weighted_blowup_f6(base_n::Int, base_adj::Vector{Int}, w::Vector{Rational{BigInt}}, F6_map::Dict{Int64,Int}, nH6::Int)
    vec = fill(BigInt(0) // BigInt(1), nH6)
    req(sum(w) == BigInt(1) // BigInt(1), "graphon weights must sum to 1")
    fact6 = BigInt(720)
    for mset in comb_with_rep(base_n, 6)
        cnts = Dict{Int,Int}()
        for x in mset; cnts[x] = get(cnts, x, 0) + 1; end
        mult = fact6
        prob = BigInt(1) // BigInt(1)
        for (x, cnt) in cnts
            for t in 2:cnt; mult = div(mult, BigInt(t)); end
            prob *= w[x]^cnt
        end
        adj = zeros(Int, 6)
        for i in 1:6
            bi = mset[i]; obi = base_adj[bi]
            for j in 1:6
                bj = mset[j]
                if bi != bj && ((obi >> (bj - 1)) & 1) != 0
                    adj[i] |= (1 << (j - 1))
                end
            end
        end
        hid = F6_map[canon_flag(6, 0, adj)]
        vec[hid] += prob * mult
    end
    req(sum(vec) == BigInt(1) // BigInt(1), "weighted blowup sum != 1")
    return vec
end

function iterated_blowup_f6_exact(base_n::Int, base_adj::Vector{Int}, F6_map::Dict{Int64,Int}, nH6::Int)
    dist = Dict{Int,Dict{Vector{Int},Rational{BigInt}}}()
    dist[1] = Dict{Vector{Int},Rational{BigInt}}(Int[0] => BigInt(1) // BigInt(1))
    for k in 2:5
        acc = Dict{Vector{Int},Rational{BigInt}}()
        denom_tot = BigInt(base_n)^k - BigInt(base_n)
        assign = Vector{Int}(undef, k)
        function gen_a(pos::Int)
            if pos > k
                if all(x -> x == assign[1], assign); return; end
                parts = Dict{Int,Vector{Int}}()
                for v in 1:k
                    b = assign[v]
                    if !haskey(parts, b); parts[b] = Int[]; end
                    push!(parts[b], v)
                end
                items = collect(parts)
                dlists = [collect(dist[length(vs)]) for (_, vs) in items]
                function rec_c(ci::Int, prob::Rational{BigInt}, adj::Vector{Int})
                    if ci > length(items)
                        for i in 1:k
                            bi = assign[i]; obi = base_adj[bi]
                            for j in 1:k
                                bj = assign[j]
                                if bi != bj && ((obi >> (bj - 1)) & 1) != 0
                                    adj[i] |= (1 << (j - 1))
                                end
                            end
                        end
                        acc[adj] = get(acc, adj, BigInt(0) // BigInt(1)) + prob // denom_tot
                        return
                    end
                    _, vs = items[ci]
                    for (sub, p) in dlists[ci]
                        na = copy(adj)
                        for (ii, u) in enumerate(vs), (jj, v) in enumerate(vs)
                            if ((sub[ii] >> (jj - 1)) & 1) != 0; na[u] |= (1 << (v - 1)); end
                        end
                        rec_c(ci + 1, prob * p, na)
                    end
                end
                rec_c(1, BigInt(1) // BigInt(1), zeros(Int, k))
                return
            end
            for b in 1:base_n; assign[pos] = b; gen_a(pos + 1); end
        end
        gen_a(1)
        dist[k] = acc
    end

    vec = fill(BigInt(0) // BigInt(1), nH6)
    denom6 = BigInt(base_n)^6 - BigInt(base_n)
    fact6 = BigInt(720)
    for mset in comb_with_rep(base_n, 6)
        if all(x -> x == mset[1], mset); continue; end
        parts = Dict{Int,Vector{Int}}()
        for v in 1:6
            b = mset[v]
            if !haskey(parts, b); parts[b] = Int[]; end
            push!(parts[b], v)
        end
        mult = fact6
        for vs in values(parts)
            for t in 2:length(vs); mult = div(mult, BigInt(t)); end
        end
        items = collect(parts)
        dlists = [collect(dist[length(vs)]) for (_, vs) in items]
        function rec_c6(ci::Int, prob::Rational{BigInt}, adj::Vector{Int})
            if ci > length(items)
                for i in 1:6
                    bi = mset[i]; obi = base_adj[bi]
                    for j in 1:6
                        bj = mset[j]
                        if bi != bj && ((obi >> (bj - 1)) & 1) != 0
                            adj[i] |= (1 << (j - 1))
                        end
                    end
                end
                hid = F6_map[canon_flag(6, 0, adj)]
                vec[hid] += prob
                return
            end
            _, vs = items[ci]
            for (sub, p) in dlists[ci]
                na = copy(adj)
                for (ii, u) in enumerate(vs), (jj, v) in enumerate(vs)
                    if ((sub[ii] >> (jj - 1)) & 1) != 0; na[u] |= (1 << (v - 1)); end
                end
                rec_c6(ci + 1, prob * p, na)
            end
        end
        rec_c6(1, mult // denom6, zeros(Int, 6))
    end
    req(sum(vec) == BigInt(1) // BigInt(1), "iterated blowup sum != 1")
    return vec
end

function verify_psd_block(L_raw::Vector{Any}, D_L::BigInt, exp_dim::Int, name::String)::Matrix{BigInt}
    req(length(L_raw) == exp_dim, name * ": bad dim")
    D = D_L * D_L
    L = Vector{Vector{BigInt}}(undef, exp_dim)
    for i in 1:exp_dim
        row = L_raw[i]::Vector{Any}
        req(length(row) == i, name * ": bad row len")
        L[i] = BigInt[x::BigInt for x in row]
        req(L[i][i] >= 1, name * ": non-positive diagonal")
    end
    Q = zeros(BigInt, exp_dim, exp_dim)
    for i in 1:exp_dim
        Li = L[i]
        for j in i:exp_dim
            Lj = L[j]
            s = BigInt(0)
            for k in 1:i
                s += Li[k] * Lj[k]
            end
            Q[i, j] = s; Q[j, i] = s
        end
    end
    # Exact Rational{BigInt} LDL^T + Sylvester leading minors > 0
    D_diag = Rational{BigInt}[(L[k][k] * L[k][k]) // D for k in 1:exp_dim]
    minor = BigInt(1) // BigInt(1)
    for k in 1:exp_dim
        req(D_diag[k] > 0, name * ": pivot <= 0")
        minor *= D_diag[k]
        req(minor > 0, name * ": minor <= 0")
    end
    # Verify exact LDL^T entrywise
    L_u = [Rational{BigInt}[L[i][k] // L[k][k] for k in 1:i] for i in 1:exp_dim]
    for i in 1:exp_dim, j in i:exp_dim
        val = BigInt(0) // BigInt(1)
        for k in 1:i
            val += L_u[i][k] * D_diag[k] * L_u[j][k]
        end
        req(val == Q[i, j] // D, name * ": LDL^T mismatch")
    end
    return Q
end

const EXPECTED_CERT_KEYS = String[
    "format", "c", "beta", "D_L", "D", "monotone_affine_all_c_ge_cstar",
    "L_f6_sos", "L_f5_lam", "L_f6_wsos", "out_reg_b",
    "lin_f6_nz", "lin_f5_nz", "ckls_g2", "ckls_g3",
]

function build_basis_ctx(basis::Dict{String,Any})
    F6_reps = [edges_to_adj(6, e) for e in basis["F6"]]
    F5_reps = [edges_to_adj(5, e) for e in basis["F5"]]
    F4_reps = [edges_to_adj(4, e) for e in basis["F4"]]
    F3_reps = [edges_to_adj(3, e) for e in basis["F3"]]
    nH6 = length(F6_reps); nH5 = length(F5_reps)
    req(nH6 == 6583 && nH5 == 317 && length(F4_reps) == 32 && length(F3_reps) == 6, "basis counts mismatch")
    F6_map = check_unique_map(6, 0, Int[], F6_reps, "F6")
    F5_map = check_unique_map(5, 0, Int[], F5_reps, "F5")
    check_unique_map(4, 0, Int[], F4_reps, "F4")
    F3_map = check_unique_map(3, 0, Int[], F3_reps, "F3")

    lam = Int[0]; beta_s = Int[0, 1]; ne_s = Int[0, 0]
    F2_lam = [edges_to_adj(2, e) for e in basis["F2_lam"]]
    F3_lam = [edges_to_adj(3, e) for e in basis["F3_lam"]]
    F4_lam = [edges_to_adj(4, e) for e in basis["F4_lam"]]
    F5_lam = [edges_to_adj(5, e) for e in basis["F5_lam"]]
    map2_lam = check_unique_map(2, 1, lam, F2_lam, "F2_lam")
    map3_lam = check_unique_map(3, 1, lam, F3_lam, "F3_lam")
    map4_lam = check_unique_map(4, 1, lam, F4_lam, "F4_lam")
    map5_lam = check_unique_map(5, 1, lam, F5_lam, "F5_lam")

    F3_beta = [edges_to_adj(3, e) for e in basis["F3_beta"]]
    F4_beta = [edges_to_adj(4, e) for e in basis["F4_beta"]]
    F5_beta = [edges_to_adj(5, e) for e in basis["F5_beta"]]
    F4_ne   = [edges_to_adj(4, e) for e in basis["F4_ne"]]
    map3_beta = check_unique_map(3, 2, beta_s, F3_beta, "F3_beta")
    map4_beta = check_unique_map(4, 2, beta_s, F4_beta, "F4_beta")
    map5_beta = check_unique_map(5, 2, beta_s, F5_beta, "F5_beta")
    map4_ne   = check_unique_map(4, 2, ne_s,   F4_ne,   "F4_ne")

    t3_bases = Any[]
    for (t, item) in enumerate(basis["t3"])
        sig = edges_to_adj(3, item["sigma"])
        F4_t = [edges_to_adj(4, e) for e in item["F4"]]
        m4 = check_unique_map(4, 3, sig, F4_t, "t3_F4")
        has5 = haskey(item, "F5")
        F5_t = has5 ? [edges_to_adj(5, e) for e in item["F5"]] : Vector{Int}[]
        m5 = has5 ? check_unique_map(5, 3, sig, F5_t, "t3_F5") : Dict{Int64,Int}()
        push!(t3_bases, (sig, F4_t, m4, F5_t, m5))
    end
    t4_bases = Any[]
    for (t, item) in enumerate(basis["t4"])
        sig = edges_to_adj(4, item["sigma"])
        F5_t = [edges_to_adj(5, e) for e in item["F5"]]
        m5 = check_unique_map(5, 4, sig, F5_t, "t4_F5")
        push!(t4_bases, (sig, F5_t, m5))
    end

    # 3 exact rational adversarial out-regular graphons
    C4_adj = Int[1 << 1, 1 << 2, 1 << 3, 1 << 0]
    r_c4_6 = iterated_blowup_f6_exact(4, C4_adj, F6_map, nH6)

    G8_adj = zeros(Int, 8)
    for i in 0:3
        nxt = mod(i + 1, 4)
        G8_adj[2*i + 1] |= (1 << (2*nxt)) | (1 << (2*nxt + 1))
        G8_adj[2*i + 2] |= (1 << (2*nxt)) | (1 << (2*nxt + 1))
    end
    G8_adj[1] ⊻= (1 << 3)
    G8_adj[1] |= (1 << 1)
    w_g8 = Rational{BigInt}[1//12, 1//6, 1//12, 1//6, 1//8, 1//8, 1//8, 1//8]
    for u in 1:8
        req(sum(w_g8[v] for v in 1:8 if ((G8_adj[u] >> (v - 1)) & 1) != 0) == 1//4, "G8^wt outdeg != 1/4")
    end
    r_g8wt_6 = weighted_blowup_f6(8, G8_adj, w_g8, F6_map, nH6)

    G5_adj = Int[1 << 1, 1 << 2, 1 << 3, 1 << 0, 1 << 1]
    r_g5it_6 = iterated_blowup_f6_exact(5, G5_adj, F6_map, nH6)

    return (
        F6_reps=F6_reps, F5_reps=F5_reps, F4_reps=F4_reps, F3_reps=F3_reps,
        nH6=nH6, nH5=nH5, F6_map=F6_map, F5_map=F5_map, F3_map=F3_map,
        F2_lam=F2_lam, F3_lam=F3_lam, F4_lam=F4_lam, F5_lam=F5_lam,
        map2_lam=map2_lam, map3_lam=map3_lam, map4_lam=map4_lam, map5_lam=map5_lam,
        F3_beta=F3_beta, F4_beta=F4_beta, F5_beta=F5_beta, F4_ne=F4_ne,
        map3_beta=map3_beta, map4_beta=map4_beta, map5_beta=map5_beta, map4_ne=map4_ne,
        t3_bases=t3_bases, t4_bases=t4_bases,
        r_c4_6=r_c4_6, r_g8wt_6=r_g8wt_6, r_g5it_6=r_g5it_6,
    )
end

function verify_c96a(cert::Dict{String,Any}, basis::Dict{String,Any}; bctx=nothing)
    check_exact_keys(cert, EXPECTED_CERT_KEYS, "root")
    req(cert["format"] isa String && !isempty(cert["format"]), "bad format")
    req(cert["monotone_affine_all_c_ge_cstar"] === true, "monotone flag must be true")
    c_arr = cert["c"]::Vector{Any}; b_arr = cert["beta"]::Vector{Any}
    req(length(c_arr) == 2 && length(b_arr) == 2, "bad c/beta len")
    c_num = c_arr[1]::BigInt; c_den = c_arr[2]::BigInt
    b_num = b_arr[1]::BigInt; b_den = b_arr[2]::BigInt
    req(c_den > 0 && b_den > 0, "bad c/beta den")
    c_rat = c_num // c_den; b_rat = b_num // b_den
    req(c_rat > 1//3 && c_rat < 1//2, "c out of range")
    # CKLS (2015) published bound: beta(G) <= (1077/1250)*gamma(G).
    # Larger beta_cert >= 1077/1250 is a sound weaker premise; beta_cert < 1077/1250 is UNPROVED and forbidden!
    req(1077//1250 <= b_rat && b_rat <= 1//1, "unsound beta below CKLS 1077/1250 or above 1")
    D_L = cert["D_L"]::BigInt; D = cert["D"]::BigInt
    req(D_L >= 1 && D == D_L * D_L, "D != D_L^2")

    ctx = bctx === nothing ? build_basis_ctx(basis) : bctx
    F6_reps = ctx.F6_reps; F5_reps = ctx.F5_reps; F4_reps = ctx.F4_reps; F3_reps = ctx.F3_reps
    nH6 = ctx.nH6; nH5 = ctx.nH5; F6_map = ctx.F6_map; F5_map = ctx.F5_map; F3_map = ctx.F3_map
    F2_lam = ctx.F2_lam; F3_lam = ctx.F3_lam; F4_lam = ctx.F4_lam; F5_lam = ctx.F5_lam
    map2_lam = ctx.map2_lam; map3_lam = ctx.map3_lam; map4_lam = ctx.map4_lam; map5_lam = ctx.map5_lam
    F3_beta = ctx.F3_beta; F4_beta = ctx.F4_beta; F5_beta = ctx.F5_beta; F4_ne = ctx.F4_ne
    map3_beta = ctx.map3_beta; map4_beta = ctx.map4_beta; map5_beta = ctx.map5_beta; map4_ne = ctx.map4_ne
    t3_bases = ctx.t3_bases; t4_bases = ctx.t4_bases

    # Verify ALL 43 PSD blocks with exact key whitelisting!
    L_sos_d = cert["L_f6_sos"]::Dict{String,Any}
    L_wsos_d = cert["L_f6_wsos"]::Dict{String,Any}
    exp_sos_keys = vcat(String["e33", "beta44", "ne44"], String["t4_" * string(t - 1) for t in 1:32])
    check_exact_keys(L_sos_d, exp_sos_keys, "L_f6_sos")
    WSOS_SPECS = [
        ("t3_2_fsig",       3, 0, 0, 0),
        ("t3_2_fbeta_0to2", 3, 2, 1, 3),
        ("t3_3_fbeta_0to2", 4, 2, 1, 3),
        ("t3_3_fbeta_2to1", 4, 2, 3, 2),
        ("t3_4_fbeta_2to0", 5, 2, 3, 1),
        ("t3_5_fsig",       6, 0, 0, 0),
        ("t3_5_fbeta_0to2", 6, 2, 1, 3),
    ]
    check_exact_keys(L_wsos_d, String[w[1] for w in WSOS_SPECS], "L_f6_wsos")
    Q_e33 = verify_psd_block(L_sos_d["e33"], D_L, length(F3_reps), "SOS:e33")
    Q_b44 = verify_psd_block(L_sos_d["beta44"], D_L, length(F4_beta), "SOS:beta44")
    Q_n44 = verify_psd_block(L_sos_d["ne44"], D_L, length(F4_ne), "SOS:ne44")
    Q_t4 = Vector{Matrix{BigInt}}(undef, 32)
    for t in 1:32
        Q_t4[t] = verify_psd_block(L_sos_d["t4_" * string(t - 1)], D_L, length(t4_bases[t][2]), "SOS:t4")
    end
    Q_f5_lam = verify_psd_block(cert["L_f5_lam"], D_L, length(F3_lam), "SOS:f5_lam")

    Q_wsos = Vector{Matrix{BigInt}}(undef, 7)
    for (iw, (wname, wt, _, _, _)) in enumerate(WSOS_SPECS)
        Q_wsos[iw] = verify_psd_block(L_wsos_d[wname], D_L, length(t3_bases[wt][2]), "WSOS:" * wname)
    end

    b_raw = cert["out_reg_b"]::Vector{Any}
    req(length(b_raw) == length(F5_lam), "out_reg_b len")
    b_int = BigInt[x::BigInt for x in b_raw]

    y6 = zeros(BigInt, 4549)
    seen_y6 = Set{Int}()
    for e in cert["lin_f6_nz"]::Vector{Any}
        req(e isa Vector{Any} && length(e) == 2, "bad lin_f6_nz entry shape")
        idx = Int(e[1]::BigInt) + 1; v = e[2]::BigInt
        req(1 <= idx <= 4549 && v >= 0, "bad lin_f6_nz")
        req(!(idx in seen_y6), "duplicate lin_f6_nz index")
        push!(seen_y6, idx)
        y6[idx] = v
    end

    g2_active = Tuple{Int,BigInt,BigInt,BigInt}[]
    g2_w_map = Dict{Int,BigInt}()
    seen_g2 = Set{Int}()
    for e in cert["ckls_g2"]::Vector{Any}
        req(e isa Vector{Any} && length(e) == 4, "bad ckls_g2 entry shape")
        idx = Int(e[1]::BigInt) + 1; pi = e[2]::BigInt; wi = e[3]::BigInt; mui = e[4]::BigInt
        req(1 <= idx <= 236 && pi >= 0 && wi >= 0 && mui >= 0 && 4 * pi * wi >= mui * mui, "bad ckls_g2 AM-GM")
        req(!(idx in seen_g2), "duplicate ckls_g2 index")
        push!(seen_g2, idx)
        push!(g2_active, (idx, pi, wi, mui))
        g2_w_map[idx] = wi
    end

    t4_sink_idx = Int[]
    for t in 1:32
        f4 = F4_reps[t]
        if any(count(r -> r != r0 && ((f4[r] >> (r0 - 1)) & 1) != 0, 1:4) == 3 for r0 in 1:4)
            push!(t4_sink_idx, t)
        end
    end
    g3_map = Dict{Int,Tuple{BigInt,BigInt,BigInt}}()
    seen_g3 = Set{Int}()
    for e in cert["ckls_g3"]::Vector{Any}
        req(e isa Vector{Any} && length(e) == 4, "bad ckls_g3 entry shape")
        idx = Int(e[1]::BigInt) + 1; pi = e[2]::BigInt; wi = e[3]::BigInt; mui = e[4]::BigInt
        req(1 <= idx <= 6 && pi >= 0 && wi >= 0 && mui >= 0 && 4 * pi * wi >= mui * mui, "bad ckls_g3 AM-GM")
        req(!(idx in seen_g3), "duplicate ckls_g3 index")
        push!(seen_g3, idx)
        g3_map[t4_sink_idx[idx]] = (pi, wi, mui)
    end

    # Key flag indices (1-based)
    idx_alpha = map2_lam[canon_flag(2, 1, Int[2, 0])]
    idx_abar  = map2_lam[canon_flag(2, 1, Int[0, 1])]
    idx_gamma = map2_lam[canon_flag(2, 1, Int[0, 0])]
    beta_S2_set = Set{Int}(i for (i, f) in enumerate(F3_beta) if f[3] == 0 && !(((f[1] >> 2) & 1) != 0 && ((f[2] >> 2) & 1) != 0))
    beta_F0_idx = first(i for (i, f) in enumerate(F3_beta) if f[3] == 0 && ((f[1] >> 2) & 1) != 0 && ((f[2] >> 2) & 1) != 0)
    idx_chibar_beta = first(i for (i, f) in enumerate(F4_beta)
        if ((f[1]>>2)&1)!=0 && ((f[2]>>2)&1)!=0 && ((f[1]>>3)&1)!=0 && ((f[2]>>3)&1)!=0 && !(((f[3]>>3)&1)!=0 || ((f[4]>>2)&1)!=0))

    # Build F_5 tensors (over 120)
    q4_f5_bases = Any[]
    for t in 1:6
        sig = Int[0, 1, 1, 1]
        for i in 1:3, j in 1:3
            if ((F3_reps[t][i] >> (j - 1)) & 1) != 0; sig[i + 1] |= (1 << j); end
        end
        flags_q = Vector{Int}[]; seen_q = Set{Int64}()
        for mo in 0:15, mi in 0:15
            if (mo & mi) != 0; continue; end
            adj = copy(sig); push!(adj, mi)
            for r in 1:4; if ((mo >> (r - 1)) & 1) != 0; adj[r] |= (1 << 4); end; end
            ok = true
            for i in 1:5, j in 1:5
                if ((adj[i] >> (j - 1)) & 1) != 0
                    for k in 1:5
                        if ((adj[j] >> (k - 1)) & 1) != 0 && ((adj[k] >> (i - 1)) & 1) != 0; ok = false; break; end
                    end
                end
                if !ok; break; end
            end
            if ok
                c = canon_flag(5, 4, adj)
                if !in(c, seen_q); push!(seen_q, c); push!(flags_q, adj); end
            end
        end
        mp_q = Dict{Int64,Int}(canon_flag(5, 4, a) => i for (i, a) in enumerate(flags_q))
        push!(q4_f5_bases, (sig, flags_q, mp_q))
    end

    t3_sig_map = Dict{Vector{Int},Int}(t3_bases[t][1] => t for t in 1:6)
    q4_sig_map = Dict{Vector{Int},Int}(q4_f5_bases[q][1] => q for q in 1:6)

    P5_lam33 = zeros(Int, length(F3_lam), length(F3_lam), nH5)
    P5_lam42 = zeros(Int, length(F4_lam), length(F2_lam), nH5)
    S5_lam4  = zeros(Int, length(F4_lam), nH5)
    P5_beta43 = zeros(Int, length(F4_beta), length(F3_beta), nH5)
    S5_beta4  = zeros(Int, length(F4_beta), nH5)
    P5_t3_44 = [zeros(Int, length(t3_bases[t][2]), length(t3_bases[t][2]), nH5) for t in 1:6]
    S5_t3_4  = [zeros(Int, length(t3_bases[t][2]), nH5) for t in 1:6]
    S5_q4_5  = [zeros(Int, length(q4_f5_bases[q][2]), nH5) for q in 1:6]

    c_l2 = Dict{Vector{Int},Int}(); c_l3 = Dict{Vector{Int},Int}(); c_l4 = Dict{Vector{Int},Int}()
    c_b3 = Dict{Vector{Int},Int}(); c_b4 = Dict{Vector{Int},Int}()
    c_t4 = [Dict{Vector{Int},Int}() for _ in 1:6]
    c_q5 = [Dict{Vector{Int},Int}() for _ in 1:6]
    @inline function lu!(cache::Dict{Vector{Int},Int}, mp::Dict{Int64,Int}, n::Int, k::Int, adj::Vector{Int})::Int
        v = get(cache, adj, 0)
        if v == 0
            v = mp[canon_flag(n, k, adj)]
            cache[adj] = v
        end
        return v
    end

    for (h, H) in enumerate(F5_reps)
        for p in PERMS_BY_LEN[5]
            p1, p2, p3, p4, p5 = p[1], p[2], p[3], p[4], p[5]
            i4 = lu!(c_l4, map4_lam, 4, 1, induce_vec(H, (p1, p2, p3, p4)))
            i2 = lu!(c_l2, map2_lam, 2, 1, induce2(H, p1, p5))
            P5_lam42[i4, i2, h] += 1; S5_lam4[i4, h] += 1
            i3a = lu!(c_l3, map3_lam, 3, 1, induce_vec(H, (p1, p2, p3)))
            i3b = lu!(c_l3, map3_lam, 3, 1, induce_vec(H, (p1, p4, p5)))
            P5_lam33[i3a, i3b, h] += 1
            if ((H[p2] >> (p1 - 1)) & 1) != 0
                b4 = lu!(c_b4, map4_beta, 4, 2, induce_vec(H, (p1, p2, p3, p4)))
                b3 = lu!(c_b3, map3_beta, 3, 2, induce_vec(H, (p1, p2, p5)))
                P5_beta43[b4, b3, h] += 1; S5_beta4[b4, h] += 1
            end
            t = get(t3_sig_map, induce_vec(H, (p1, p2, p3)), 0)
            if t != 0
                m4 = t3_bases[t][3]
                j4a = lu!(c_t4[t], m4, 4, 3, induce_vec(H, (p1, p2, p3, p4)))
                j4b = lu!(c_t4[t], m4, 4, 3, induce_vec(H, (p1, p2, p3, p5)))
                P5_t3_44[t][j4a, j4b, h] += 1; S5_t3_4[t][j4a, h] += 1
            end
            q = get(q4_sig_map, induce_vec(H, (p1, p2, p3, p4)), 0)
            if q != 0
                mq = q4_f5_bases[q][3]
                S5_q4_5[q][lu!(c_q5[q], mq, 5, 4, induce_vec(H, (p1, p2, p3, p4, p5))), h] += 1
            end
        end
    end

    f5_lin_by_desc = Dict{String,Tuple{Vector{Int},Vector{Int}}}()
    for q in 1:6
        Fq = q4_f5_bases[q][2]; S5 = S5_q4_5[q]
        sig_v = Int[sum(S5[i, h] for i in 1:length(Fq)) for h in 1:nH5]
        v0 = zeros(Int, nH5); vc = -sig_v
        for (i, fadj) in enumerate(Fq)
            if fadj[5] != 0; continue; end
            if all(((fadj[r] >> 4) & 1) != 0 for r in 1:4)
                for h in 1:nH5; vc[h] += S5[i, h]; end
            else
                for h in 1:nH5; v0[h] += S5[i, h]; end
            end
        end
        f5_lin_by_desc["ind4_q" * string(q - 1)] = (v0, vc)
    end
    for t in (3, 6)
        F4_t = t3_bases[t][2]; S4 = S5_t3_4[t]; P44 = P5_t3_44[t]
        sig_v = Int[sum(S4[i, h] for i in 1:length(F4_t)) for h in 1:nH5]
        S2_idx = Int[i for (i, f) in enumerate(F4_t) if f[4] == 0 && !all(((f[r] >> 3) & 1) != 0 for r in 1:3)]
        F0_idx = first(i for (i, f) in enumerate(F4_t) if f[4] == 0 && all(((f[r] >> 3) & 1) != 0 for r in 1:3))
        v0 = Int[sum(S4[i, h] for i in S2_idx) for h in 1:nH5]
        vc = Int[-sig_v[h] + S4[F0_idx, h] for h in 1:nH5]
        f5_lin_by_desc["ind3_t" * string(t - 1)] = (v0, vc)
        for g in 1:length(F4_t)
            gv0 = Int[sum(P44[g, i, h] for i in S2_idx) for h in 1:nH5]
            gvc = Int[-sum(P44[g, i, h] for i in 1:length(F4_t)) + P44[g, F0_idx, h] for h in 1:nH5]
            f5_lin_by_desc["ind3_t" * string(t - 1) * "_g" * string(g - 1)] = (gv0, gvc)
        end
    end
    for g in 1:length(F4_lam)
        v0 = Int[P5_lam42[g, idx_gamma, h] for h in 1:nH5]
        vc = Int[-(P5_lam42[g, idx_abar, h] + v0[h]) for h in 1:nH5]
        f5_lin_by_desc["ind1_g" * string(g - 1)] = (v0, vc)
    end
    for g in 1:length(F4_beta)
        v0 = Int[sum(P5_beta43[g, i, h] for i in beta_S2_set) for h in 1:nH5]
        vc = Int[-sum(P5_beta43[g, i, h] for i in 1:length(F3_beta)) + P5_beta43[g, beta_F0_idx, h] for h in 1:nH5]
        f5_lin_by_desc["ind2_beta_g" * string(g - 1)] = (v0, vc)
    end
    for t in 1:6
        F4_t = t3_bases[t][2]; nf = length(F4_t); P44 = P5_t3_44[t]
        out_r = Int[sum(((f[r] >> 3) & 1) != 0 ? (1 << (r - 1)) : 0 for r in 1:3) for f in F4_t]
        in_r = Int[f[4] for f in F4_t]
        unique_in = sort(unique(Int[x for x in in_r if x != 0]))
        seen_T = Set{Vector{Int}}()
        for mb in 1:((1 << length(unique_in)) - 1)
            Bm = Int[unique_in[b] for b in 1:length(unique_in) if ((mb >> (b - 1)) & 1) != 0]
            T = Int[i for i in 1:nf if all((out_r[i] & bm) != 0 for bm in Bm)]
            if isempty(T) || in(T, seen_T); continue; end
            push!(seen_T, T); T_set = Set(T)
            R = Int[j for j in 1:nf if !in(j, T_set) && any((out_r[i] & in_r[j]) == 0 for i in T)]
            if length(T) + length(R) == nf; continue; end
            notT = Int[j for j in 1:nf if !in(j, T_set)]
            for h_idx in T
                v0 = Int[sum(P44[h_idx, j, h] for j in R) for h in 1:nH5]
                vc = Int[-sum(P44[h_idx, j, h] for j in notT) for h in 1:nH5]
                f5_lin_by_desc["cond3_t" * string(t - 1) * "_T" * string(length(T)) * "_h" * string(h_idx - 1) * "_m" * string(mb)] = (v0, vc)
            end
        end
    end

    G2_vt5 = Vector{Int}[]; G2_vs5 = Vector{Int}[]
    for t in (3, 6)
        F4_t = t3_bases[t][2]
        S2_idx = Int[i for (i, f) in enumerate(F4_t) if f[4] == 0 && !all(((f[r] >> 3) & 1) != 0 for r in 1:3)]
        for g in 1:length(F4_t)
            push!(G2_vt5, Int[S5_t3_4[t][g, h] for h in 1:nH5])
            push!(G2_vs5, Int[sum(P5_t3_44[t][g, i, h] for i in S2_idx) for h in 1:nH5])
        end
    end
    for g in 1:length(F4_lam)
        push!(G2_vt5, Int[S5_lam4[g, h] for h in 1:nH5])
        push!(G2_vs5, Int[P5_lam42[g, idx_gamma, h] for h in 1:nH5])
    end
    for g in 1:length(F4_beta)
        push!(G2_vt5, Int[S5_beta4[g, h] for h in 1:nH5])
        push!(G2_vs5, Int[sum(P5_beta43[g, i, h] for i in beta_S2_set) for h in 1:nH5])
    end
    req(length(G2_vt5) == 236, "G2_vt5 len")

    # Accumulate F_5 A5, B5
    A5 = zeros(BigInt, nH5); B5 = zeros(BigInt, nH5)
    for h5 in 1:nH5
        s = BigInt(0)
        for i in 1:14, j in 1:14
            v = P5_lam33[i, j, h5]
            if v != 0; s += Q_f5_lam[i, j] * v; end
        end
        A5[h5] += s * b_den
    end
    seen_f5 = Set{String}()
    for e in cert["lin_f5_nz"]::Vector{Any}
        req(e isa Vector{Any} && length(e) == 3, "bad lin_f5_nz entry shape")
        desc = e[2]::String; yi = e[3]::BigInt
        req(haskey(f5_lin_by_desc, desc) && yi >= 0, "bad lin_f5_nz")
        req(!(desc in seen_f5), "duplicate lin_f5_nz desc")
        push!(seen_f5, desc)
        v0, vc = f5_lin_by_desc[desc]
        for h5 in 1:nH5
            if v0[h5] != 0; A5[h5] += yi * v0[h5] * b_den; end
            if vc[h5] != 0; B5[h5] += yi * vc[h5] * b_den; end
        end
    end
    for (idx, pi, wi, mui) in g2_active
        vt = G2_vt5[idx]; vs = G2_vs5[idx]
        for h5 in 1:nH5
            if vs[h5] != 0 || vt[h5] != 0
                A5[h5] += mui * vs[h5] * b_den + pi * b_num * vt[h5]
                B5[h5] -= mui * vt[h5] * b_den
            end
        end
    end

    # Lift F_5 -> F_6
    A_int = zeros(BigInt, nH6); B_int = zeros(BigInt, nH6)
    c_f5 = Dict{Vector{Int},Int}()
    for (h6, H) in enumerate(F6_reps)
        sa = BigInt(0); sb = BigInt(0)
        for drop in 1:6
            vs = NTuple{5,Int}(v for v in 1:6 if v != drop)
            h5 = lu!(c_f5, F5_map, 5, 0, induce_vec(H, vs))
            sa += A5[h5]; sb += B5[h5]
        end
        A_int[h6] = sa; B_int[h6] = sb
    end

    # Setup F_6 offsets and lookup tables
    t3_S2_F0 = Dict{Int,Tuple{Set{Int},Int}}()
    t3_chi5 = Dict{Int,Int}()
    for t in (3, 6)
        F4_t = t3_bases[t][2]; F5_t = t3_bases[t][4]
        S2 = Set{Int}(i for (i, f) in enumerate(F4_t) if f[4] == 0 && !all(((f[r] >> 3) & 1) != 0 for r in 1:3))
        F0 = first(i for (i, f) in enumerate(F4_t) if f[4] == 0 && all(((f[r] >> 3) & 1) != 0 for r in 1:3))
        chi = first(i for (i, f) in enumerate(F5_t)
            if all(((f[r]>>3)&1)!=0 && ((f[r]>>4)&1)!=0 for r in 1:3) && !(((f[4]>>4)&1)!=0 || ((f[5]>>3)&1)!=0))
        t3_S2_F0[t] = (S2, F0); t3_chi5[t] = chi
    end
    t4_sink_off = Dict{Int,Int}()
    t4_sink_S2_F0 = Dict{Int,Tuple{Set{Int},Int}}()
    cur_off = 1429 + 1621 + length(t3_bases[3][4]) + length(t3_bases[6][4])
    for t in t4_sink_idx
        F5_t = t4_bases[t][2]
        t4_sink_off[t] = cur_off
        S2 = Set{Int}(i for (i, f) in enumerate(F5_t) if f[5] == 0 && !all(((f[r] >> 4) & 1) != 0 for r in 1:4))
        F0l = Int[i for (i, f) in enumerate(F5_t) if f[5] == 0 && all(((f[r] >> 4) & 1) != 0 for r in 1:4)]
        t4_sink_S2_F0[t] = (S2, isempty(F0l) ? -1 : F0l[1])
        cur_off += length(F5_t)
    end
    p5_off = cur_off
    req(p5_off + 32 == 4549, "y6 layout")

    sig4_to_t4 = Dict{Vector{Int},Int}(t4_bases[t][1] => t for t in 1:32)
    sig5_to_p5 = Dict{Vector{Int},Int}()
    for t in 1:32
        s5 = Int[0, 1, 1, 1, 1]
        for i in 1:4, j in 1:4
            if ((F4_reps[t][i] >> (j - 1)) & 1) != 0; s5[i + 1] |= (1 << j); end
        end
        sig5_to_p5[s5] = t
    end
    wsos_by_t = Dict{Int,Vector{Tuple{Int,Int,Int,Int}}}()
    for (iw, (_, wt, wk, wa, wb)) in enumerate(WSOS_SPECS)
        push!(get!(wsos_by_t, wt, Tuple{Int,Int,Int,Int}[]), (iw, wk, wa, wb))
    end

    # Precompute index combinations
    e33_splits = Tuple{NTuple{3,Int},NTuple{3,Int}}[]
    for a in 1:6, b in (a+1):6, c in (b+1):6
        rem = NTuple{3,Int}(v for v in 1:6 if v != a && v != b && v != c)
        push!(e33_splits, ((a, b, c), rem))
    end
    lam52_ch = Tuple{Int,Int,NTuple{4,Int}}[]
    for r in 1:6, ex in 1:6
        if ex == r; continue; end
        push!(lam52_ch, (r, ex, NTuple{4,Int}(v for v in 1:6 if v != r && v != ex)))
    end
    lam43_ch = Tuple{Int,NTuple{3,Int},NTuple{2,Int}}[]
    for r in 1:6
        others = Int[v for v in 1:6 if v != r]
        for i in 1:5, j in (i+1):5, k in (j+1):5
            v1 = (others[i], others[j], others[k])
            v2 = NTuple{2,Int}(v for v in others if v != v1[1] && v != v1[2] && v != v1[3])
            push!(lam43_ch, (r, v1, v2))
        end
    end
    ord2_44 = Tuple{Int,Int,NTuple{2,Int},NTuple{2,Int}}[]
    ord2_53 = Tuple{Int,Int,Int,NTuple{3,Int}}[]
    for r0 in 1:6, r1 in 1:6
        if r0 == r1; continue; end
        rem = Int[v for v in 1:6 if v != r0 && v != r1]
        for i in 1:4, j in (i+1):4
            v1 = (rem[i], rem[j])
            v2 = NTuple{2,Int}(v for v in rem if v != v1[1] && v != v1[2])
            push!(ord2_44, (r0, r1, v1, v2))
        end
        for ex in rem
            push!(ord2_53, (r0, r1, ex, NTuple{3,Int}(v for v in rem if v != ex)))
        end
    end
    ord3_ch = Tuple{NTuple{3,Int},NTuple{3,Int}}[]
    for r0 in 1:6, r1 in 1:6, r2 in 1:6
        if r0 == r1 || r0 == r2 || r1 == r2; continue; end
        push!(ord3_ch, ((r0, r1, r2), NTuple{3,Int}(v for v in 1:6 if v != r0 && v != r1 && v != r2)))
    end
    ord4_ch = Tuple{NTuple{4,Int},NTuple{2,Int}}[]
    for r0 in 1:6, r1 in 1:6, r2 in 1:6, r3 in 1:6
        if r0==r1 || r0==r2 || r0==r3 || r1==r2 || r1==r3 || r2==r3; continue; end
        push!(ord4_ch, ((r0, r1, r2, r3), NTuple{2,Int}(v for v in 1:6 if v!=r0 && v!=r1 && v!=r2 && v!=r3)))
    end

    c_f3 = Dict{Vector{Int},Int}()
    c_l4_6 = Dict{Vector{Int},Int}(); c_l5_6 = Dict{Vector{Int},Int}()
    c_b4_6 = Dict{Vector{Int},Int}(); c_b5_6 = Dict{Vector{Int},Int}(); c_n4_6 = Dict{Vector{Int},Int}()
    c_t3_f5 = Dict{Int,Dict{Vector{Int},Int}}(3 => Dict{Vector{Int},Int}(), 6 => Dict{Vector{Int},Int}())
    c_t3_f4 = [Dict{Vector{Int},Int}() for _ in 1:6]
    c_t4_f5 = [Dict{Vector{Int},Int}() for _ in 1:32]

    t3_2_off = 1429 + 1621
    t3_5_off = t3_2_off + length(t3_bases[3][4])
    g2_t3_5_off = length(t3_bases[3][2])

    for (h6, H) in enumerate(F6_reps)
        sa = BigInt(0); sb = BigInt(0)

        # 1) e33
        for (v1, v2) in e33_splits
            i1 = lu!(c_f3, F3_map, 3, 0, induce_vec(H, v1))
            i2 = lu!(c_f3, F3_map, 3, 0, induce_vec(H, v2))
            sa += Q_e33[i1, i2] * 36
        end

        # 2) lam52 + S_lam5
        for (r, ex, rest4) in lam52_ch
            g = lu!(c_l5_6, map5_lam, 5, 1, induce_vec(H, (r, rest4[1], rest4[2], rest4[3], rest4[4])))
            bg = b_int[g]
            if bg != 0
                sb -= bg * 24
                if ((H[r] >> (ex - 1)) & 1) != 0; sa += bg * 24; end
            end
            yi = y6[g]
            if yi != 0
                if ((H[r] >> (ex - 1)) & 1) != 0
                    # alpha -> 0
                elseif ((H[ex] >> (r - 1)) & 1) != 0
                    sb -= yi * 24
                else
                    sa += yi * 24; sb -= yi * 24
                end
            end
        end

        # 3) lam43 chi
        for (r, v1, (a, b)) in lam43_ch
            if ((H[r]>>(a-1))&1)!=0 && ((H[r]>>(b-1))&1)!=0 && !(((H[a]>>(b-1))&1)!=0 || ((H[b]>>(a-1))&1)!=0)
                g = lu!(c_l4_6, map4_lam, 4, 1, induce_vec(H, (r, v1[1], v1[2], v1[3])))
                wi = get(g2_w_map, 42 + g, BigInt(0))
                if wi != 0; sa += wi * 12; end
            end
        end

        # 4) beta44 & ne44
        for (r0, r1, v1, v2) in ord2_44
            if ((H[r1] >> (r0 - 1)) & 1) != 0
                i1 = lu!(c_b4_6, map4_beta, 4, 2, induce_vec(H, (r0, r1, v1[1], v1[2])))
                i2 = lu!(c_b4_6, map4_beta, 4, 2, induce_vec(H, (r0, r1, v2[1], v2[2])))
                sa += Q_b44[i1, i2] * 4
                if i1 == idx_chibar_beta
                    wi = get(g2_w_map, 147 + i2, BigInt(0))
                    if wi != 0; sa += wi * 4; end
                end
            elseif ((H[r0] >> (r1 - 1)) & 1) == 0
                i1 = lu!(c_n4_6, map4_ne, 4, 2, induce_vec(H, (r0, r1, v1[1], v1[2])))
                i2 = lu!(c_n4_6, map4_ne, 4, 2, induce_vec(H, (r0, r1, v2[1], v2[2])))
                sa += Q_n44[i1, i2] * 4
            end
        end

        # 5) beta53
        for (r0, r1, ex, v1) in ord2_53
            if ((H[r1] >> (r0 - 1)) & 1) != 0
                g = lu!(c_b5_6, map5_beta, 5, 2, induce_vec(H, (r0, r1, v1[1], v1[2], v1[3])))
                yi = y6[1429 + g]
                if yi != 0
                    k3 = lu!(c_b3, map3_beta, 3, 2, induce_vec(H, (r0, r1, ex)))
                    if in(k3, beta_S2_set); sa += yi * 6; end
                    if k3 != beta_F0_idx; sb -= yi * 6; end
                end
            end
        end

        # 6) Order-3: t3_2, t3_5 + 7 WSOS
        for (p3, rem) in ord3_ch
            t = get(t3_sig_map, induce_vec(H, p3), 0)
            if t == 0; continue; end
            r0, r1, r2 = p3; a, b, cv = rem
            if t == 3 || t == 6
                m4 = t3_bases[t][3]; m5 = t3_bases[t][5]
                t_off = (t == 3) ? t3_2_off : t3_5_off
                g2_off = (t == 3) ? 0 : g2_t3_5_off
                S2, F0 = t3_S2_F0[t]; chi = t3_chi5[t]
                for (ex, u1, u2) in ((a, b, cv), (b, a, cv), (cv, a, b))
                    g = lu!(c_t3_f5[t], m5, 5, 3, induce_vec(H, (r0, r1, r2, u1, u2)))
                    k4 = lu!(c_t3_f4[t], m4, 4, 3, induce_vec(H, (r0, r1, r2, ex)))
                    yi = y6[t_off + g]
                    if yi != 0
                        if in(k4, S2); sa += yi * 2; end
                        if k4 != F0; sb -= yi * 2; end
                    end
                    if g == chi
                        wi = get(g2_w_map, g2_off + k4, BigInt(0))
                        if wi != 0; sa += wi * 2; end
                    end
                end
            end
            if haskey(wsos_by_t, t)
                m4 = t3_bases[t][3]; specs_t = wsos_by_t[t]
                ia = lu!(c_t3_f4[t], m4, 4, 3, induce_vec(H, (r0, r1, r2, a)))
                ib = lu!(c_t3_f4[t], m4, 4, 3, induce_vec(H, (r0, r1, r2, b)))
                ic = lu!(c_t3_f4[t], m4, 4, 3, induce_vec(H, (r0, r1, r2, cv)))
                for (i1, i2, w) in ((ia, ib, cv), (ib, ia, cv), (ia, ic, b), (ic, ia, b), (ib, ic, a), (ic, ib, a))
                    for (iw, wk, wa, wb) in specs_t
                        qv = Q_wsos[iw][i1, i2]
                        if qv == 0; continue; end
                        if wk == 0
                            any_in = (((H[w]>>(r0-1))&1)!=0) || (((H[w]>>(r1-1))&1)!=0) || (((H[w]>>(r2-1))&1)!=0)
                            if !any_in
                                if !((((H[r0]>>(w-1))&1)!=0) && (((H[r1]>>(w-1))&1)!=0) && (((H[r2]>>(w-1))&1)!=0))
                                    sa += qv; sb -= qv
                                end
                            else
                                sb -= qv
                            end
                        else
                            u = p3[wa]; v = p3[wb]
                            any_in = (((H[w]>>(u-1))&1)!=0) || (((H[w]>>(v-1))&1)!=0)
                            if !any_in
                                if !((((H[u]>>(w-1))&1)!=0) && (((H[v]>>(w-1))&1)!=0))
                                    sa += qv; sb -= qv
                                end
                            else
                                sb -= qv
                            end
                        end
                    end
                end
            end
        end

        # 7) Order-4 SOS + sink t4 + p5
        indegs = Int[count(u -> ((H[u] >> (v - 1)) & 1) != 0, 1:6) for v in 1:6]
        t4_g3 = Dict{Int,Vector{Int}}()
        for (p4, (a, b)) in ord4_ch
            r0, r1, r2, r3 = p4
            t = get(sig4_to_t4, induce_vec(H, p4), 0)
            if t != 0
                m5 = t4_bases[t][3]
                f1 = induce_vec(H, (r0, r1, r2, r3, a))
                f2 = induce_vec(H, (r0, r1, r2, r3, b))
                i1 = lu!(c_t4_f5[t], m5, 5, 4, f1)
                i2 = lu!(c_t4_f5[t], m5, 5, 4, f2)
                sa += 2 * Q_t4[t][i1, i2]
                if haskey(t4_sink_off, t)
                    soff = t4_sink_off[t]; S2, F0 = t4_sink_S2_F0[t]
                    y1 = y6[soff + i1]
                    if y1 != 0
                        if in(i2, S2); sa += y1; end
                        if i2 != F0; sb -= y1; end
                    end
                    y2 = y6[soff + i2]
                    if y2 != 0
                        if in(i1, S2); sa += y2; end
                        if i1 != F0; sb -= y2; end
                    end
                    st = get!(t4_g3, t, Int[0, 0, 0])
                    st[1] += 2
                    if f1[5] == 0 && !all(((f1[r] >> 4) & 1) != 0 for r in 1:4); st[2] += 1; end
                    if f2[5] == 0 && !all(((f2[r] >> 4) & 1) != 0 for r in 1:4); st[2] += 1; end
                    if all(((f1[r] >> 4) & 1) != 0 && ((f2[r] >> 4) & 1) != 0 for r in 1:4)
                        if !(((H[a] >> (b - 1)) & 1) != 0 || ((H[b] >> (a - 1)) & 1) != 0); st[3] += 2; end
                    end
                end
            end
            if indegs[r0] >= 4
                for (r4, w) in ((a, b), (b, a))
                    q = get(sig5_to_p5, induce_vec(H, (r0, r1, r2, r3, r4)), 0)
                    if q != 0
                        yq = y6[p5_off + q]
                        if yq != 0
                            sb -= yq
                            if !any(((H[w] >> (u - 1)) & 1) != 0 for u in (r0, r1, r2, r3, r4))
                                if all(((H[u] >> (w - 1)) & 1) != 0 for u in (r0, r1, r2, r3, r4))
                                    sb += yq
                                else
                                    sa += yq
                                end
                            end
                        end
                    end
                end
            end
        end

        A_int[h6] += sa * b_den
        B_int[h6] += sb * b_den
        for (t, st) in t4_g3
            if haskey(g3_map, t)
                pi, wi, mui = g3_map[t]
                A_int[h6] += mui * st[2] * b_den + pi * b_num * st[1] + wi * st[3] * b_den
                B_int[h6] -= mui * st[1] * b_den
            end
        end
    end

    # Check ALL 6,583 graphs!
    worst_root = BigInt(0) // BigInt(1)
    worst_h = 0
    bad_F = 0; bad_B = 0
    denom_F = BigInt(720) * D * b_den * c_den
    denom_B = BigInt(720) * D * b_den
    max_F = A_int[1] * c_den + B_int[1] * c_num
    max_B = B_int[1]
    for h in 1:nH6
        fv = A_int[h] * c_den + B_int[h] * c_num
        bv = B_int[h]
        if fv >= 0; bad_F += 1; end
        if bv > 0; bad_B += 1; end
        if fv > max_F; max_F = fv; end
        if bv > max_B; max_B = bv; end
        req(bv < 0, "B_int >= 0")
        rt = A_int[h] // (-bv)
        if rt > worst_root; worst_root = rt; worst_h = h - 1; end
    end
    req(bad_F == 0, "F(c*) >= 0 violations")
    req(bad_B == 0, "F'(c*) > 0 violations")
    req(worst_root < c_rat, "exact_root >= c*")

    # 3 Adversarial out-regular graphons: F(c_g, r_g) >= 0 and F(c*, r_g) < 0
    for (gname, cg, rg) in (
        ("iter_C4", BigInt(1)//BigInt(3), ctx.r_c4_6),
        ("G8_wt",   BigInt(1)//BigInt(4), ctx.r_g8wt_6),
        ("iter_G5", BigInt(1)//BigInt(4), ctx.r_g5it_6),
    )
        val_cg = sum((A_int[h] + cg * B_int[h]) * rg[h] for h in 1:nH6) // denom_B
        val_cs = sum((A_int[h] * c_den + B_int[h] * c_num) * rg[h] for h in 1:nH6) // denom_F
        req(val_cg >= 0, "adversarial graphon soundness fail: " * gname)
        req(val_cs < 0,  "adversarial graphon refutation fail: " * gname)
    end

    return (c_rat=c_rat, worst_root=worst_root, worst_h=worst_h,
            max_F=max_F // denom_F, max_B=max_B // denom_B,
            A_int=A_int, B_int=B_int, b_den=b_den, D=D, bctx=ctx)
end

function run_negative_controls(cert::Dict{String,Any}, basis::Dict{String,Any}, bctx)
    passed = 0
    function expect_rej(name::String, fn)
        ok = false
        try
            fn()
        catch e
            if e isa CertError
                ok = true
            else
                rethrow(e)
            end
        end
        req(ok, "NC NOT rejected: " * name)
        passed += 1
    end
    expect_rej("NC1_json_float", () -> parse_json_strict(Vector{UInt8}(codeunits("{\"c\":0.33839}"))))
    expect_rej("NC2_bad_psd_diag", () -> begin
        c2 = deepcopy(cert)
        c2["L_f5_lam"][1][1] = BigInt(0)
        verify_c96a(c2, basis; bctx=bctx)
    end)
    expect_rej("NC3_bad_amgm_e2e", () -> begin
        c3 = deepcopy(cert)
        c3["ckls_g2"][1][4] = (c3["ckls_g2"][1][4]::BigInt) + BigInt(10)^12
        verify_c96a(c3, basis; bctx=bctx)
    end)
    expect_rej("NC4_overtight_c_e2e", () -> begin
        c4 = deepcopy(cert)
        c4["c"] = Any[BigInt(33838), BigInt(100000)]
        verify_c96a(c4, basis; bctx=bctx)
    end)
    expect_rej("NC5_unsound_beta_below_ckls_e2e", () -> begin
        c5 = deepcopy(cert)
        c5["beta"] = Any[BigInt(1076), BigInt(1250)]
        verify_c96a(c5, basis; bctx=bctx)
    end)
    expect_rej("NC6_dup_ckls_g2_overwrite_e2e", () -> begin
        c6 = deepcopy(cert)
        push!(c6["ckls_g2"], Any[BigInt(0), BigInt(0), BigInt(0), BigInt(0)])
        verify_c96a(c6, basis; bctx=bctx)
    end)
    expect_rej("NC7_schema_extra_key_e2e", () -> begin
        c7 = deepcopy(cert)
        c7["rogue_field"] = BigInt(1)
        verify_c96a(c7, basis; bctx=bctx)
    end)
    return passed
end

function main()
    t0 = time_ns()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c96a_ub_cert.json")
    basis_path = length(ARGS) >= 2 ? ARGS[2] : joinpath(@__DIR__, "f6_basis_graphs.json")
    craw = read(cert_path); braw = read(basis_path)
    csha = bytes2hex(sha256(craw)); bsha = bytes2hex(sha256(braw))
    cert = parse_json_strict(craw)
    basis = parse_json_strict(braw)
    res = verify_c96a(cert, basis)
    nc = run_negative_controls(cert, basis, res.bctx)
    ms = div(time_ns() - t0, 1000000)
    println("ENGINE2_JULIA_PASS")
    println("  cert_sha256       = ", csha)
    println("  basis_sha256      = ", bsha)
    println("  c_star            = ", numerator(res.c_rat), "/", denominator(res.c_rat))
    println("  exact_root        = ", numerator(res.worst_root), "/", denominator(res.worst_root))
    println("  exact_root_dec12  = ", format_dec(res.worst_root, 12)[2:end], " (row H_", res.worst_h, ")")
    println("  max_F_dec8        = ", format_dec(res.max_F, 8))
    println("  max_dF_dec8       = ", format_dec(res.max_B, 8))
    println("  graphons_checked  = 3/3 PASS (iter_C4, G8_wt, iter_G5)")
    println("  negative_controls = ", nc, "/7 REJECTED")
    println("  elapsed_ms        = ", ms)
end

main()
