# Independent Engine 2 (Julia BigInt/Rational{BigInt}) verifier for C_75a (Metric TSP subtour LP gap).
# Zero @assert macros, zero Float64 in any verification decision, independent exact rational algebra,
# Gu (2026) calibration, and 6 forged negative controls.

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

function parse_rat(pair)::Rational{BigInt}
    req(pair isa Vector && length(pair) == 2 && pair[1] isa BigInt && pair[2] isa BigInt && pair[2] > 0, "invalid rational pair")
    return pair[1] // pair[2]
end

struct SongRow
    h::Rational{BigInt}
    r0::Rational{BigInt}
    q::Rational{BigInt}
    p::Rational{BigInt}
    s::Rational{BigInt}
    d0::Rational{BigInt}
    alpha::Rational{BigInt}
    V_star::Rational{BigInt}
    f::Rational{BigInt}
    chi::Rational{BigInt}
    gamma::Rational{BigInt}
    sigma::Rational{BigInt}
    a::Rational{BigInt}
    a_b::Rational{BigInt}
end

function derive_row(rd::Dict{String, Any}, d0::Rational{BigInt}, rid::String)::SongRow
    h = parse_rat(rd["h"])
    r0 = parse_rat(rd["r0"])
    q = parse_rat(rd["q"])
    p = parse_rat(rd["p"])
    s = parse_rat(rd["s"])
    req(h > 0 && r0 > 0 && q > 0 && p > 0 && s > 0, "row $rid non-positive param")
    alpha = 2 * d0
    V_star = (BigInt(1) // BigInt(2)) + q * h
    f = 1 - (2 * ((q + 1) * h + 2 * d0 * h)) / (1 + 2 * q * h) - (BigInt(1) // BigInt(10)^11)
    vartheta = (1 - r0) * (1 - 2 * r0 - 2 * d0) / (1 + d0) - (BigInt(1) // BigInt(10)^9)
    chi = vartheta * r0
    gamma = 1 - chi
    sigma = chi + 2 * chi * chi + d0
    req(1 - sigma - 2 * d0 > 0, "row $rid sigma denom")
    rho = 1 - (sigma + 5 * d0 + 2 * d0 * sigma + 6 * d0 * d0) / (1 - sigma - 2 * d0)
    a = p * r0 * (vartheta * rho - 2 * d0 / r0 - (BigInt(1) // BigInt(10)^9))
    a_b = p * (s - (1 + d0) * ((BigInt(7) // BigInt(4)) + h / 2 + 3 * d0 / 2) - 2 * d0 * s)

    req(a > 0 && a_b > a && p > a, "row $rid ordering")
    req(p * (1 - gamma * (1 + alpha)) >= a, "row $rid gamma-alpha")
    req(sigma < (BigInt(1) // BigInt(10)) && 2 - 3 * V_star > (BigInt(1) // BigInt(10)), "row $rid structural")
    vf_rhs = (BigInt(1) // BigInt(2)) - h - 2 * d0 * h - (BigInt(1) // BigInt(10)^11) * V_star
    req(V_star * f == vf_rhs && vf_rhs > 0, "row $rid V_star*f identity")
    req(p * (gamma * f - (BigInt(92) // BigInt(100))) >= a_b - a && p * gamma * f >= a_b, "row $rid D3 upper")
    return SongRow(h, r0, q, p, s, d0, alpha, V_star, f, chi, gamma, sigma, a, a_b)
end

function eval_row_interval(dr::SongRow, t_hi::Rational{BigInt}, z_res::Rational{BigInt}, u_cut::Rational{BigInt})
    d0 = dr.d0
    d = 7 * t_hi
    req(0 < t_hi < (BigInt(1) // BigInt(10)) && d <= d0, "t_hi/d range")
    req(2 * dr.sigma + d < 1 && dr.chi * (1 + d) + dr.chi * dr.sigma <= dr.sigma, "non-bad structural")
    req(z_res > 0 && (BigInt(1) // BigInt(10)) <= u_cut < dr.V_star, "z_res/u_cut range")
    req((BigInt(1) // BigInt(5)) + z_res <= dr.V_star * dr.f && dr.f * u_cut + z_res <= dr.V_star * dr.f, "proper subset demand")
    req(2 * d0 - d > (1 + 2 * d0) * d / 2 && d0 + (BigInt(1) // BigInt(10)^11) * dr.V_star > (1 + 2 * d0) * d / 2, "proper subset slack")
    req((1 + 2 * d0) * ((BigInt(3) // BigInt(4)) - dr.h / 2) > (BigInt(1) // BigInt(10)) + z_res, "n>=5 slope")
    req((1 + 2 * d0) * (4 - d / 2 - (BigInt(5) // BigInt(2)) * ((BigInt(1) // BigInt(2)) + dr.h)) > 2 + d + 5 * ((BigInt(1) // BigInt(10)) + z_res), "n=5 supply")
    req((1 + 2 * d0) * (3 - d / 2 - ((BigInt(1) // BigInt(2)) + dr.h)) > 2 + d + (BigInt(2) // BigInt(5)) + 2 * z_res, "n=4 1-bad")
    req((1 + 2 * d0) * (2 - 2 * dr.h - d / 2) > dr.f * (2 + d) + 4 * z_res, "n=4 2-bad")

    qM = (dr.s * dr.p) / (1 - d / 2)
    c_B = (5 * (1 + t_hi + d / 2 + (2 + t_hi) * qM) + 4 * (21 * d + 28 * (2 + t_hi) * qM)) / (1 - d)
    b0 = dr.a_b - c_B * t_hi
    req(b0 >= dr.a, "b0 < a")

    K_poly = b0 * (1 - d / 2) / (2 + t_hi)
    K_nonbad = dr.a * (1 - dr.sigma / 2)
    K_bad_lo = (dr.a * ((BigInt(3) // BigInt(2)) - dr.h - u_cut) + dr.p * dr.gamma * z_res) / (2 + t_hi)
    B_num = (b0 - dr.a) * u_cut - dr.a * ((BigInt(1) // BigInt(2)) + dr.h)
    K_bad_hi = min(dr.a + B_num / 2, dr.a + B_num / (2 + t_hi))
    K_deg = min(K_nonbad, K_bad_lo, K_bad_hi)
    req(K_deg > 0 && K_poly > 0, "non-positive K")
    return K_deg, K_poly
end

function verify_cert(cert::Dict{String, Any})
    d0 = parse_rat(cert["d0"])
    req(d0 == (BigInt(2) // BigInt(10)^8), "d0 mismatch")
    derived = Dict{String, SongRow}()
    for (rid, rd) in cert["song_rows"]
        derived[rid] = derive_row(rd, d0, rid)
    end

    # Mix schedule
    tot_mix = BigInt(0) // BigInt(1)
    prev_hi = BigInt(0) // BigInt(1)
    for e in cert["mix_schedule"]
        t_lo = parse_rat(e["t_lo"]); t_hi = parse_rat(e["t_hi"])
        req(t_lo >= prev_hi && t_lo < t_hi, "mix interval order")
        prev_hi = t_hi
        lam = parse_rat(e["lambda"])
        req(0 <= lam <= 1, "lambda out of [0,1]")
        kd1, kp1 = eval_row_interval(derived[string(e["row1"])], t_hi, parse_rat(e["z_res1"]), parse_rat(e["u_cut1"]))
        kd2, kp2 = eval_row_interval(derived[string(e["row2"])], t_hi, parse_rat(e["z_res2"]), parse_rat(e["u_cut2"]))
        k_r = min(lam * kd1 + (1 - lam) * kd2, lam * kp1 + (1 - lam) * kp2)
        pos_rate = k_r / (1 + k_r)
        req(pos_rate > 5 * t_hi * (2 + t_hi) / (1 - t_hi), "mix integrand <= 0")
        contrib = pos_rate * (t_hi - t_lo) / ((2 + t_lo) * (2 + t_hi)) - (BigInt(5) // BigInt(2)) * (t_hi^2 - t_lo^2) / ((1 - t_hi) * (2 + t_hi))
        req(contrib > 0, "mix contrib <= 0")
        tot_mix += contrib
    end

    # Single schedule
    tot_single = BigInt(0) // BigInt(1)
    prev_hi = BigInt(0) // BigInt(1)
    for e in cert["single_schedule"]
        t_lo = parse_rat(e["t_lo"]); t_hi = parse_rat(e["t_hi"])
        req(t_lo >= prev_hi && t_lo < t_hi, "single interval order")
        prev_hi = t_hi
        kd, kp = eval_row_interval(derived[string(e["row"])], t_hi, parse_rat(e["z_res"]), parse_rat(e["u_cut"]))
        k_r = min(kd, kp)
        pos_rate = k_r / (1 + k_r)
        req(pos_rate > 5 * t_hi * (2 + t_hi) / (1 - t_hi), "single integrand <= 0")
        contrib = pos_rate * (t_hi - t_lo) / ((2 + t_lo) * (2 + t_hi)) - (BigInt(5) // BigInt(2)) * (t_hi^2 - t_lo^2) / ((1 - t_hi) * (2 + t_hi))
        req(contrib > 0, "single contrib <= 0")
        tot_single += contrib
    end

    cb = cert["claimed_bounds"]
    req(tot_mix >= parse_rat(cb["mix_saving_lb"]) && tot_mix > parse_rat(cb["mix_headline_saving"]), "mix headline")
    req(tot_single >= parse_rat(cb["single_saving_lb"]) && tot_single > parse_rat(cb["single_headline_saving"]), "single headline")
    gu = parse_rat(cb["gu2026_exact_saving"])
    req(tot_single > gu && tot_mix > gu, "beat Gu2026")
    return (tot_mix=tot_mix, tot_single=tot_single, gu=gu)
end

function fmt_e18(q::Rational{BigInt})
    scaled = fld(numerator(q) * BigInt(10)^26, denominator(q))
    w = fld(scaled, BigInt(10)^8)
    f = mod(scaled, BigInt(10)^8)
    return "$(w).$(lpad(string(f), 8, '0'))e-18"
end

function main()
    cert = parse_json_file(joinpath(@__DIR__, "c75a_ub_cert.json"))
    res = verify_cert(cert)
    println("[ENGINE2 PASS] C_75a verified in Julia BigInt/Rational{BigInt}")
    println("               2-row mix saving   >= $(fmt_e18(res.tot_mix))")
    println("               pure single saving >= $(fmt_e18(res.tot_single))")
    println("               Gu (2026) exact    =  $(fmt_e18(res.gu))")

    # 6 negative controls
    muts = Tuple{String, Function}[
        ("lambda_gt_1", c -> (c["mix_schedule"][1]["lambda"] = Any[BigInt(10001), BigInt(10000)])),
        ("overlap", c -> (c["mix_schedule"][5]["t_lo"] = c["mix_schedule"][4]["t_lo"])),
        ("u_cut_maxflow", c -> (c["mix_schedule"][1]["u_cut1"] = Any[BigInt(53), BigInt(100)])),
        ("z_res_n4", c -> (c["mix_schedule"][1]["z_res1"] = Any[BigInt(1), BigInt(10)])),
        ("d_gt_d0", c -> (c["mix_schedule"][end]["t_hi"] = Any[BigInt(3), BigInt(10)^9])),
        ("over_optimistic", c -> (c["claimed_bounds"]["mix_headline_saving"] = Any[BigInt(508), BigInt(10)^20])),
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
