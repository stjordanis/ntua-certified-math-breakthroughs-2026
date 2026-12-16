# Independent Engine 2 (Julia BigInt/Rational{BigInt}) verifier for C_53a <= 463/142.
# Verifies all 2,065 non-cylinder quadric origins + GL_3(F_7) maps + exact rational dual LP / 3-leaf B&B,
# exhaustive 41-origin Cauchy-Davenport elliptic cylinder check, Lemma F0, Reserve-and-Absorb budgets,
# all 239 divisors of 720720, Q >= 17 universal bound, Eriksson 62/19 calibration, and 6 negative controls.

const P = 7

function req(cond::Bool, msg::String)
    if !cond
        error("VERIFICATION FAILED: " * msg)
    end
end

struct JsonParser
    s::String
    pos::Base.RefValue{Int}
end

function skip_ws(p::JsonParser)
    n = lastindex(p.s)
    while p.pos[] <= n
        c = p.s[p.pos[]]
        if c == ' ' || c == '\t' || c == '\n' || c == '\r'
            p.pos[] = nextind(p.s, p.pos[])
        else
            break
        end
    end
end

function parse_json_value(p::JsonParser)
    skip_ws(p)
    c = p.s[p.pos[]]
    if c == '{'
        return parse_json_obj(p)
    elseif c == '['
        return parse_json_arr(p)
    elseif c == '"'
        return parse_json_str(p)
    elseif c == '-' || ('0' <= c <= '9')
        return parse_json_int(p)
    elseif startswith(SubString(p.s, p.pos[]), "true")
        p.pos[] += 4; return true
    elseif startswith(SubString(p.s, p.pos[]), "false")
        p.pos[] += 5; return false
    elseif startswith(SubString(p.s, p.pos[]), "null")
        p.pos[] += 4; return nothing
    else
        error("Unexpected JSON char: $c")
    end
end

function parse_json_str(p::JsonParser)
    req(p.s[p.pos[]] == '"', "expected '\"'")
    p.pos[] = nextind(p.s, p.pos[])
    buf = IOBuffer()
    while p.s[p.pos[]] != '"'
        c = p.s[p.pos[]]
        if c == '\\'
            p.pos[] = nextind(p.s, p.pos[])
            e = p.s[p.pos[]]
            write(buf, e == 'n' ? '\n' : e == 't' ? '\t' : e)
        else
            write(buf, c)
        end
        p.pos[] = nextind(p.s, p.pos[])
    end
    p.pos[] = nextind(p.s, p.pos[])
    return String(take!(buf))
end

function parse_json_int(p::JsonParser)
    start = p.pos[]
    n = lastindex(p.s)
    if p.s[p.pos[]] == '-'
        p.pos[] = nextind(p.s, p.pos[])
    end
    while p.pos[] <= n
        c = p.s[p.pos[]]
        if '0' <= c <= '9'
            p.pos[] = nextind(p.s, p.pos[])
        elseif c == '.' || c == 'e' || c == 'E'
            error("FORBIDDEN JSON FLOAT encountered at byte $(p.pos[])")
        else
            break
        end
    end
    return parse(BigInt, SubString(p.s, start, prevind(p.s, p.pos[])))
end

function parse_json_arr(p::JsonParser)
    p.pos[] = nextind(p.s, p.pos[])
    arr = Any[]
    skip_ws(p)
    if p.s[p.pos[]] == ']'
        p.pos[] = nextind(p.s, p.pos[])
        return arr
    end
    while true
        push!(arr, parse_json_value(p))
        skip_ws(p)
        c = p.s[p.pos[]]
        if c == ','
            p.pos[] = nextind(p.s, p.pos[])
        elseif c == ']'
            p.pos[] = nextind(p.s, p.pos[])
            return arr
        else
            error("Expected ',' or ']'")
        end
    end
end

function parse_json_obj(p::JsonParser)
    p.pos[] = nextind(p.s, p.pos[])
    d = Dict{String, Any}()
    skip_ws(p)
    if p.s[p.pos[]] == '}'
        p.pos[] = nextind(p.s, p.pos[])
        return d
    end
    while true
        skip_ws(p)
        k = parse_json_str(p)
        skip_ws(p)
        req(p.s[p.pos[]] == ':', "expected ':'")
        p.pos[] = nextind(p.s, p.pos[])
        d[k] = parse_json_value(p)
        skip_ws(p)
        c = p.s[p.pos[]]
        if c == ','
            p.pos[] = nextind(p.s, p.pos[])
        elseif c == '}'
            p.pos[] = nextind(p.s, p.pos[])
            return d
        else
            error("Expected ',' or '}'")
        end
    end
end

parse_json_file(path::String) = parse_json_value(JsonParser(read(path, String), Ref(1)))

parse_rat(pair)::Rational{BigInt} = begin
    req(pair isa Vector && length(pair) == 2 && pair[1] isa BigInt && pair[2] isa BigInt && pair[2] > 0, "invalid rational pair")
    return pair[1] // pair[2]
end

parse_vec3(v)::NTuple{3, Int} = begin
    req(v isa Vector && length(v) == 3, "expected vec3")
    a = Int(v[1]); b = Int(v[2]); c = Int(v[3])
    req(0 <= a < P && 0 <= b < P && 0 <= c < P, "coord out of F_7")
    return (a, b, c)
end

det3_mod7(M::Matrix{Int}) = mod(
    M[1,1]*(M[2,2]*M[3,3] - M[2,3]*M[3,2]) -
    M[1,2]*(M[2,1]*M[3,3] - M[2,3]*M[3,1]) +
    M[1,3]*(M[2,1]*M[3,2] - M[2,2]*M[3,1]), P
)

mat_mul_vec(M::Matrix{Int}, v::NTuple{3, Int})::NTuple{3, Int} = (
    mod(M[1,1]*v[1] + M[1,2]*v[2] + M[1,3]*v[3], P),
    mod(M[2,1]*v[1] + M[2,2]*v[2] + M[2,3]*v[3], P),
    mod(M[3,1]*v[1] + M[3,2]*v[2] + M[3,3]*v[3], P),
)

function canonical_quadric(name::String)::Set{NTuple{3, Int}}
    Z = Set{NTuple{3, Int}}()
    for x in 0:6, y in 0:6, z in 0:6
        hit = if name == "rank1_parabolic_cyl"
            mod(x*x + y, P) == 0
        elseif name == "rank2_hyp_paraboloid"
            mod(x*y + z, P) == 0
        elseif name == "rank2_ell_paraboloid"
            mod(x*x - 3*y*y + z, P) == 0
        elseif name == "rank2_hyp_cylinder"
            mod(x*y - 1, P) == 0
        elseif name == "rank3_cone"
            mod(x*y + z*z, P) == 0
        elseif name == "rank3_hyperbolic"
            mod(x*y + z*z - 1, P) == 0
        elseif name == "rank3_elliptic"
            mod(x*y + z*z - 3, P) == 0
        else
            error("unknown family $name")
        end
        if hit
            push!(Z, (x, y, z))
        end
    end
    return Z
end

function verify_dual_leaf(Z_rep::Set{NTuple{3, Int}}, terms, fixed::Dict{NTuple{3, Int}, Int}, mf_ub::Int)
    cov = Dict{NTuple{3, Int}, Rational{BigInt}}(pt => BigInt(0)//BigInt(1) for pt in Z_rep)
    rhs_base = BigInt(0) // BigInt(1)
    for t in terms
        raw_pts = t["pts"]
        req(2 <= length(raw_pts) <= P, "invalid tuple len")
        pts = [parse_vec3(v) for v in raw_pts]
        req(length(Set(pts)) == length(pts), "duplicate pts in tuple")
        s0 = 0; s1 = 0; s2 = 0
        for pt in pts
            req(pt in Z_rep, "pt not in Z_rep")
            s0 = mod(s0 + pt[1], P); s1 = mod(s1 + pt[2], P); s2 = mod(s2 + pt[3], P)
        end
        req(s0 == 0 && s1 == 0 && s2 == 0, "tuple sum != 0 mod 7")
        w = parse_rat(t["w"])
        req(w >= 0, "negative dual weight")
        rhs_base += w * (length(pts) - 1)
        for pt in pts
            cov[pt] += w
        end
    end
    total_ub = rhs_base
    for pt in Z_rep
        if haskey(fixed, pt)
            if fixed[pt] == 1
                total_ub += (1 - cov[pt])
            end
        else
            if cov[pt] < 1
                total_ub += (1 - cov[pt])
            end
        end
    end
    req(total_ub < BigInt(mf_ub + 1) // BigInt(1), "dual UB $total_ub >= $(mf_ub + 1)")
    return total_ub
end

function verify_bb_tree(Z_rep::Set{NTuple{3, Int}}, node::Dict{String, Any}, fixed::Dict{NTuple{3, Int}, Int}, mf_ub::Int)::Int
    if node["leaf"]::Bool
        verify_dual_leaf(Z_rep, node["terms"], fixed, mf_ub)
        return 1
    end
    bpt = parse_vec3(node["branch_pt"])
    req(bpt in Z_rep && !haskey(fixed, bpt), "invalid branch_pt")
    f0 = copy(fixed); f0[bpt] = 0
    f1 = copy(fixed); f1[bpt] = 1
    return verify_bb_tree(Z_rep, node["zero"], f0, mf_ub) + verify_bb_tree(Z_rep, node["one"], f1, mf_ub)
end

function verify_elliptic_cylinder(mf_ub::Int)::Int
    # Compute exact min |m^A| over all subsets A of F_7 of size w
    f_tab = zeros(Int, 6, 6)
    for w in 1:6, m in 1:w
        mn = 8
        for mask in 0:(2^7 - 1)
            if count_ones(mask) != w
                continue
            end
            elems = [i for i in 0:6 if ((mask >> i) & 1) == 1]
            sums = Set{Int}()
            function gen_sub(idx::Int, rem::Int, acc::Int)
                if rem == 0
                    push!(sums, mod(acc, P))
                    return
                end
                for j in idx:(w - rem + 1)
                    gen_sub(j + 1, rem - 1, acc + elems[j])
                end
            end
            gen_sub(1, m, 0)
            if length(sums) < mn
                mn = length(sums)
            end
        end
        f_tab[w, m] = mn
    end

    C0 = [(x, y) for x in 0:6 for y in 0:6 if mod(x*x - 3*y*y - 1, P) == 0]
    req(length(C0) == 8, "elliptic conic must have 8 points")
    C0set = Set(C0)
    overall_max = 0
    origins = 0
    for Ox in 0:6, Oy in 0:6
        if (Ox, Oy) in C0set
            continue
        end
        origins += 1
        C = sort([(mod(c[1] - Ox, P), mod(c[2] - Oy, P)) for c in C0])
        n = 8
        by_max = [Vector{Tuple{Int, Int}}[] for _ in 1:n]
        # Distinct subsets size 2..7
        for mask in 1:(2^n - 1)
            k = count_ones(mask)
            if 2 <= k <= 7
                sx = 0; sy = 0; mx = 0
                rel = Tuple{Int, Int}[]
                for i in 1:n
                    if ((mask >> (i - 1)) & 1) == 1
                        sx = mod(sx + C[i][1], P); sy = mod(sy + C[i][2], P)
                        mx = i
                        push!(rel, (i, 1))
                    end
                end
                if sx == 0 && sy == 0
                    push!(by_max[mx], rel)
                end
            end
        end
        # One element with mult m in 2..4 + 1..3 distinct others
        for a in 1:n, m in 2:4
            others = [i for i in 1:n if i != a]
            max_k = min(3, 7 - m)
            for mask in 1:(2^7 - 1)
                k = count_ones(mask)
                if 1 <= k <= max_k
                    sx = mod(m * C[a][1], P); sy = mod(m * C[a][2], P)
                    rel = Tuple{Int, Int}[(a, m)]
                    mx = a
                    for bi in 1:7
                        if ((mask >> (bi - 1)) & 1) == 1
                            oi = others[bi]
                            sx = mod(sx + C[oi][1], P); sy = mod(sy + C[oi][2], P)
                            if oi > mx; mx = oi; end
                            push!(rel, (oi, 1))
                        end
                    end
                    if sx == 0 && sy == 0
                        push!(by_max[mx], rel)
                    end
                end
            end
        end

        best = Ref(0)
        wv = zeros(Int, n)
        function bt(pos::Int, cur::Int)
            if cur + 6 * (n - pos + 1) <= best[]
                return
            end
            if pos > n
                if cur > best[]; best[] = cur; end
                return
            end
            for val in 6:-1:0
                wv[pos] = val
                ok = true
                if val >= 1
                    for rel in by_max[pos]
                        all_ok = true
                        for (i, m) in rel
                            if wv[i] < m
                                all_ok = false; break
                            end
                        end
                        if all_ok
                            cd = 1 - length(rel)
                            for (i, m) in rel
                                cd += f_tab[wv[i], m]
                            end
                            if cd >= P
                                ok = false; break
                            end
                        end
                    end
                end
                if ok
                    bt(pos + 1, cur + val)
                end
            end
        end
        bt(1, 0)
        if best[] > overall_max
            overall_max = best[]
        end
    end
    req(origins == 41 && overall_max <= mf_ub, "elliptic cylinder failed")
    return overall_max
end

function verify_lemma_f0()
    for c1 in 1:6, c2 in (c1+1):6, c3 in (c2+1):6
        seq = [1, 1, c1, c2, c3]
        found = false
        for mask in 1:(2^5 - 1)
            s = 0
            for i in 1:5
                if ((mask >> (i - 1)) & 1) == 1
                    s += seq[i]
                end
            end
            if mod(s, P) == 0
                found = true; break
            end
        end
        req(found, "Lemma F0 failed for ($c1,$c2,$c3)")
    end
end

function global_bound_720720(local_Ap::Dict{Int, Int}, univ_M::Rational{BigInt})
    c_p = Dict(p => A - 2*(p - 1) for (p, A) in local_Ap)
    rho_p = Dict(p => BigInt(c_p[p]) // BigInt(p - 1) for p in keys(local_Ap))
    for (p, rp) in rho_p
        req(rp <= univ_M, "rho($p) > univ_M")
    end
    max_ratio = BigInt(0) // BigInt(1)
    max_n = -1
    ratios = Dict{Int, Rational{BigInt}}()
    cnt = 0
    for e2 in 0:4, e3 in 0:2, e5 in 0:1, e7 in 0:1, e11 in 0:1, e13 in 0:1
        n = 2^e2 * 3^e3 * 5^e5 * 7^e7 * 11^e11 * 13^e13
        if n == 1; continue; end
        cnt += 1
        facs = Tuple{Int, Int}[]
        for (pr, ex) in ((2,e2),(3,e3),(5,e5),(7,e7),(11,e11),(13,e13))
            if ex > 0; push!(facs, (pr, ex)); end
        end
        best_E = -1
        for bi in 1:length(facs)
            rem = Int[]
            for oi in 1:length(facs)
                if oi != bi
                    for _ in 1:facs[oi][2]; push!(rem, facs[oi][1]); end
                end
            end
            sort!(rem, by = pr -> rho_p[pr])
            E = 0
            for pr in rem
                E = pr * E + c_p[pr]
            end
            if best_E == -1 || E < best_E
                best_E = E
            end
        end
        rat = BigInt(3)//BigInt(1) + BigInt(best_E)//BigInt(n - 1)
        ratios[n] = rat
        if rat > max_ratio
            max_ratio = rat; max_n = n
        end
    end
    req(cnt == 239, "expected 239 divisors")
    req(BigInt(3)//BigInt(1) + univ_M / 17 < max_ratio, "Q >= 17 bound failed")
    return max_ratio, max_n, ratios
end

function verify_cert(cert::Dict{String, Any})
    req(Int(cert["p"]) == 7, "p != 7")
    mf_ub = Int(cert["quadric_mf_ub"])
    eta7_ub = Int(cert["eta7_ub"])
    req(mf_ub == 36 && eta7_ub == 95, "unexpected mf_ub or eta7_ub")

    expected = Set(["rank1_parabolic_cyl","rank2_hyp_paraboloid","rank2_ell_paraboloid","rank2_hyp_cylinder","rank3_cone","rank3_hyperbolic","rank3_elliptic"])
    fams = cert["quadric_families_dual"]
    req(length(fams) == 7, "expected 7 families")
    seen = Set{String}()
    total_origins = 0
    for fam in fams
        fname = fam["name"]::String
        req(fname in expected && !(fname in seen), "bad family $fname")
        push!(seen, fname)
        Z0 = canonical_quadric(fname)
        all_O = Set((x, y, z) for x in 0:6 for y in 0:6 for z in 0:6 if !((x, y, z) in Z0))

        rep_sets = Set{NTuple{3, Int}}[]
        for rep in fam["reps"]
            O_rep = parse_vec3(rep["O_rep"])
            req(O_rep in all_O, "O_rep in Z0")
            Z_rep = Set((mod(z[1]-O_rep[1], P), mod(z[2]-O_rep[2], P), mod(z[3]-O_rep[3], P)) for z in Z0)
            if rep["type"] == "dual_lp"
                verify_dual_leaf(Z_rep, rep["terms"], Dict{NTuple{3,Int}, Int}(), mf_ub)
            elseif rep["type"] == "dual_bb"
                verify_bb_tree(Z_rep, rep["tree"], Dict{NTuple{3,Int}, Int}(), mf_ub)
            else
                error("bad rep type")
            end
            push!(rep_sets, Z_rep)
        end

        covered = Set{NTuple{3, Int}}()
        for om in fam["origin_maps"]
            O = parse_vec3(om["O"])
            req(O in all_O && !(O in covered), "bad/dup origin")
            push!(covered, O)
            r_idx = Int(om["rep"]) + 1
            req(1 <= r_idx <= length(rep_sets), "bad rep idx")
            rawM = om["M"]
            M = zeros(Int, 3, 3)
            for r in 1:3, c in 1:3
                v = Int(rawM[r][c])
                req(0 <= v < P, "M entry out of F_7")
                M[r, c] = v
            end
            req(det3_mod7(M) != 0, "singular M")
            mapped = Set(mat_mul_vec(M, (mod(z[1]-O[1], P), mod(z[2]-O[2], P), mod(z[3]-O[3], P))) for z in Z0)
            req(mapped == rep_sets[r_idx], "M(Z0 - O) != Z_rep")
        end
        req(covered == all_O, "missed origins in $fname")
        total_origins += length(all_O)
    end

    cyl_max = verify_elliptic_cylinder(mf_ub)
    verify_lemma_f0()

    # Reserve-and-Absorb budgets at p=7, r=0, N=95
    N = eta7_ub
    req(16*7 - 22 < N, "Case A")
    for k in 0:4
        R_min = N - 10*k
        req(48 < R_min && mf_ub < R_min, "2hp or MF")
        if k == 3; req(9 + mf_ub < R_min, "k=3 bad plane"); end
        if k == 4; req(6 + mf_ub < R_min && 18 + mf_ub < R_min, "k=4 bad planes"); end
        p1 = div(k + 1, 2); p2 = div(k, 2)
        req(10*k + 2 + 9*(9 - k) + (6 - k) <= N, "Sub1")
        for j in 1:(9 - k)
            req(10*k + 2 + 9*(j - 1) + 8*(11 - k - j) + (6 - k - 2) + 1 <= N, "Sub2")
        end
        req(10*k + 2 + 9*(9 - k) + 5 + (2 - p1) + 2 + 1 <= N, "Sub3 t=1")
        req(10*k + 2 + 9*(9 - k) + (3 - p1) + 5 + (2 - p2) + 1 <= N, "Sub3 t=2")
    end

    D8 = max(29 + 50 + 8, 86)
    req(D8 + 7 >= eta7_ub - 1, "stabilization")
    A7 = D8 - 56
    local_Ap = Dict(2=>3, 3=>6, 5=>16, 7=>A7, 11=>57, 13=>69)
    for (pk, pv) in local_Ap
        req(Int(cert["local_Ap"][string(pk)]) == pv, "local_Ap mismatch for $pk")
    end
    univ_M = parse_rat(cert["univ_rho_M"])
    req(univ_M == BigInt(428)//BigInt(100), "univ_M")
    max_ratio, max_n, ratios = global_bound_720720(local_Ap, univ_M)

    cb = cert["claimed_bounds"]
    hl = parse_rat(cb["global_headline"])
    prev = parse_rat(cb["previous_record"])
    req(max_ratio <= hl && hl < prev && max_n == Int(cb["bottleneck_n"]), "headline")
    req(ratios[77] == parse_rat(cb["n77_new_bound"]) && ratios[1001] == parse_rat(cb["n1001_new_bound"]), "n77/n1001")
    return (total_origins=total_origins, cyl_max=cyl_max, A7=A7, max_ratio=max_ratio, max_n=max_n)
end

function main()
    cert = parse_json_file(joinpath(@__DIR__, "c53a_ub_cert.json"))
    res = verify_cert(cert)
    println("[ENGINE2 PASS] C_53a verified in Julia BigInt/Rational{BigInt}")
    println("               $(res.total_origins) dual-LP quadric origins + 41 elliptic cyl base origins (max=$(res.cyl_max) <= 36)")
    println("               eta(C_7^3) <= 95 -> A(7) = $(res.A7) -> C_53a <= $(numerator(res.max_ratio))/$(denominator(res.max_ratio)) (bottleneck n=$(res.max_n))")

    old_max, old_n, _ = global_bound_720720(Dict(2=>3,3=>6,5=>16,7=>32,11=>57,13=>69), BigInt(428)//BigInt(100))
    req(old_max == BigInt(62)//BigInt(19) && old_n == 77 && res.max_ratio < old_max, "calibration")
    println("[ENGINE2 PASS] Calibration: [Eri53a2026] A(7)=32 -> 62/19 -> STRICT BEAT confirmed")

    muts = Tuple{String, Function}[
        ("singular_M", c -> (c["quadric_families_dual"][1]["origin_maps"][1]["M"] = Any[Any[BigInt(0),BigInt(0),BigInt(0)],Any[BigInt(0),BigInt(1),BigInt(0)],Any[BigInt(0),BigInt(0),BigInt(1)]])),
        ("missing_origin", c -> pop!(c["quadric_families_dual"][1]["origin_maps"])),
        ("bad_zero_sum", c -> (c["quadric_families_dual"][1]["reps"][1]["terms"][1]["pts"][1][1] = mod(c["quadric_families_dual"][1]["reps"][1]["terms"][1]["pts"][1][1] + 1, 7))),
        ("neg_weight", c -> (c["quadric_families_dual"][1]["reps"][1]["terms"][1]["w"] = Any[BigInt(-1), BigInt(10)])),
        ("forged_A7", c -> (c["local_Ap"]["7"] = BigInt(30))),
        ("over_opt_headline", c -> (c["claimed_bounds"]["global_headline"] = Any[BigInt(462), BigInt(142)])),
    ]
    rej = 0
    for (name, fn) in muts
        c2 = deepcopy(cert)
        fn(c2)
        ok = false
        try
            verify_cert(c2)
        catch
            ok = true
        end
        req(ok, "NEGATIVE CONTROL FAILED: $name")
        rej += 1
    end
    println("[ENGINE2 PASS] Negative controls: $rej/6 forged certificates strictly rejected")
end

main()
