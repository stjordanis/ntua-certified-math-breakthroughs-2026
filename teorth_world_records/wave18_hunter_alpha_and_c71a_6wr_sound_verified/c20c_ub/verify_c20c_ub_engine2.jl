# Independent Engine 2 (Julia BigInt/Rational{BigInt}) verifier for C_20c K=8 certificate.
# Uses independent degree-9/10 Taylor bounds for exp(-y) (vs degree-7/8 in Python Engine 1),
# zero @assert macros, zero Float64 in any verification decision, and 6 forged negative controls.

function req(cond::Bool, msg::String)
    if !cond
        error("VERIFICATION FAILED: " * msg)
    end
end

# Minimal zero-dependency strict JSON parser (rejects floats in exact certificates!)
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
            error("Expected ',' or ']' in JSON array, got $c")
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
            error("Expected ',' or '}' in JSON object, got $c")
        end
    end
end

parse_json_file(path::String) = parse_json_value(JsonParser(read(path, String), Ref(1)))

parse_rat(pair)::Rational{BigInt} = begin
    req(pair isa Vector && length(pair) == 2 && pair[1] isa BigInt && pair[2] isa BigInt && pair[2] > 0, "invalid rational pair")
    return pair[1] // pair[2]
end

ceil_div(a::BigInt, b::BigInt)::BigInt = fld(a + b - 1, b)

function verify_machin_pi_lb(pi_lb::Rational{BigInt})
    function arctan_bounds(inv_x::Int, odd_terms::Int)
        x = BigInt(1) // BigInt(inv_x)
        x2 = x * x
        s = BigInt(0) // BigInt(1)
        pw = x
        for j in 0:(2 * odd_terms - 1)
            term = pw // BigInt(2 * j + 1)
            s = iseven(j) ? (s + term) : (s - term)
            pw *= x2
        end
        return s, s + pw // BigInt(4 * odd_terms + 1)
    end
    a5_lo, a5_hi = arctan_bounds(5, 16)
    a239_lo, a239_hi = arctan_bounds(239, 6)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    req(pi_lb < pi_lo && pi_lo < pi_hi, "Machin pi_lb certification failed")
    return pi_lo, pi_hi
end

# Independent degree-9/10 alternating Taylor bounds for exp(-y) after range reduction y <= 1/16
function exp_neg_bounds_fp(x::Rational{BigInt}, scale::BigInt)::Tuple{BigInt, BigInt}
    req(x >= 0, "exp_neg requires x >= 0")
    if x == 0
        return scale, scale
    end
    num = numerator(x)
    den = denominator(x)
    r = 0
    while 16 * num > den
        den *= 2
        r += 1
    end
    y = num // den
    term = BigInt(1) // BigInt(1)
    s_odd = BigInt(1) // BigInt(1)
    for k in 1:9
        term = -term * y // BigInt(k)
        s_odd += term
    end
    t10 = s_odd + (y^10) // BigInt(3628800)  # 10! = 3628800
    lo = fld(numerator(s_odd) * scale, denominator(s_odd))
    hi = ceil_div(numerator(t10) * scale, denominator(t10))
    lo = max(BigInt(0), lo)
    hi = min(scale, hi)
    for _ in 1:r
        lo = fld(lo * lo, scale)
        hi = ceil_div(hi * hi, scale)
    end
    req(0 <= lo <= hi <= scale, "invalid exp enclosure")
    return lo, hi
end

function phi_point_lb_fp(u::Rational{BigInt}, w0::Rational{BigInt}, a::Rational{BigInt}, atoms::Vector{Tuple{Rational{BigInt}, Rational{BigInt}}}, scale::BigInt)::BigInt
    _, exp_au_ub = exp_neg_bounds_fp(a * u, scale)
    total = fld(numerator(w0) * (scale - exp_au_ub), denominator(w0))
    for (s_k, c_k) in atoms
        exp_su_lb, _ = exp_neg_bounds_fp(s_k * u, scale)
        cu = c_k * u
        total += fld(numerator(cu) * exp_su_lb, denominator(cu))
    end
    return total
end

function interval_lb_fp(L::Rational{BigInt}, R::Rational{BigInt}, w0::Rational{BigInt}, a::Rational{BigInt}, atoms::Vector{Tuple{Rational{BigInt}, Rational{BigInt}}}, scale::BigInt)::BigInt
    pL = phi_point_lb_fp(L, w0, a, atoms, scale)
    pR = phi_point_lb_fp(R, w0, a, atoms, scale)
    m_ub = BigInt(0)
    for (s_k, c_k) in atoms
        diff = s_k * R - 2
        if diff > 0
            _, exp_sL_ub = exp_neg_bounds_fp(s_k * L, scale)
            coeff = c_k * s_k * diff
            m_ub += ceil_div(numerator(coeff) * exp_sL_ub, denominator(coeff))
        end
    end
    w = R - L
    w2_8 = (w * w) // 8
    pen = ceil_div(m_ub * numerator(w2_8), denominator(w2_8))
    return min(pL, pR) - pen
end

function verify_cert(cert::Dict{String, Any}; check_claimed::Bool=true)
    scale = cert["scale"]::BigInt
    req(scale >= BigInt(10)^10, "invalid scale")
    pi_lb = parse_rat(cert["pi_lb"])
    verify_machin_pi_lb(pi_lb)

    w0 = parse_rat(cert["w0"])
    a = parse_rat(cert["a"])
    req(w0 > 1 && a > 0, "invalid w0 or a")

    sqrt_a_ub_fp = cert["sqrt_a_ub_fp"]::BigInt
    req(sqrt_a_ub_fp > 0 && numerator(a) * scale^2 <= sqrt_a_ub_fp^2 * denominator(a), "sqrt_a_ub_fp witness failed")

    atoms = Tuple{Rational{BigInt}, Rational{BigInt}}[]
    I_ub_fp = ceil_div(2 * numerator(w0) * sqrt_a_ub_fp, denominator(w0))
    for (idx, ad) in enumerate(cert["atoms"])
        s_k = parse_rat(ad["s"])
        c_k = parse_rat(ad["c"])
        inv_fp = ad["inv_sqrt_s_ub_fp"]::BigInt
        req(s_k > 0 && c_k > 0 && inv_fp > 0, "atom $idx non-positive")
        req(scale^2 * denominator(s_k) <= inv_fp^2 * numerator(s_k), "atom $idx inv_sqrt_s_ub_fp failed")
        I_ub_fp += ceil_div(numerator(c_k) * inv_fp, denominator(c_k))
        push!(atoms, (s_k, c_k))
    end

    U_max_int = cert["U_max"]::BigInt
    req(U_max_int > 1, "invalid U_max")
    U_max = U_max_int // BigInt(1)

    _, exp_tail_ub = exp_neg_bounds_fp(a * U_max, scale)
    tail_lb_fp = fld(numerator(w0) * (scale - exp_tail_ub), denominator(w0))
    req(tail_lb_fp >= scale, "tail check failed")

    grid = [parse_rat(pt) for pt in cert["grid"]]
    req(length(grid) >= 2 && grid[1] == 1//1 && grid[end] == U_max, "invalid grid endpoints")

    min_lb_fp = tail_lb_fp
    for j in 1:(length(grid) - 1)
        req(grid[j] < grid[j + 1], "grid not strictly increasing at $j")
        lb = interval_lb_fp(grid[j], grid[j + 1], w0, a, atoms, scale)
        req(lb >= scale, "interval $j failed: $lb < $scale")
        if lb < min_lb_fp
            min_lb_fp = lb
        end
    end

    I_ub = I_ub_fp // scale
    C_buser_ub = (I_ub * I_ub) / pi_lb

    if check_claimed && haskey(cert, "claimed_bounds")
        cb = cert["claimed_bounds"]
        req(I_ub_fp <= cb["I_ub_fp"]::BigInt, "I_ub_fp exceeds claimed")
        cb_h = parse_rat(cb["C_buser_headline"])
        bk_h = parse_rat(cb["C_20c_BK2026_headline"])
        kls_h = parse_rat(cb["C_20c_KLS14_headline"])
        bk_cp = parse_rat(cb["BK2026_CP"])
        kls_cp = parse_rat(cb["KLS14_CP"])
        req(C_buser_ub < cb_h, "C_buser headline failed")
        req(C_buser_ub * bk_cp < bk_h * bk_h, "BK2026 headline failed")
        req(C_buser_ub * kls_cp < kls_h * kls_h, "KLS14 headline failed")
    end

    return (I_ub_fp=I_ub_fp, C_buser_ub=C_buser_ub, tail_lb_fp=tail_lb_fp, min_lb_fp=min_lb_fp, n_intervals=length(grid) - 1)
end

function run_negative_controls(cert::Dict{String, Any})
    muts = Tuple{String, Function}[
        ("forged_sqrt_a", c -> (c["sqrt_a_ub_fp"] = c["sqrt_a_ub_fp"] - 1)),
        ("forged_inv_sqrt_s", c -> (c["atoms"][1]["inv_sqrt_s_ub_fp"] = c["atoms"][1]["inv_sqrt_s_ub_fp"] - 1)),
        ("forged_pi_lb", c -> (c["pi_lb"] = Any[BigInt(3141592653589794), BigInt(10)^15])),
        ("bad_tail", c -> (c["U_max"] = BigInt(4000); c["grid"][end] = Any[BigInt(4000), BigInt(1)])),
        ("shrunk_c1", c -> (c["atoms"][1]["c"] = Any[c["atoms"][1]["c"][1] - BigInt(10)^5, c["atoms"][1]["c"][2]])),
        ("over_optimistic_headline", c -> (c["claimed_bounds"]["C_buser_headline"] = Any[BigInt(25187), BigInt(10000)])),
    ]
    rejected = 0
    for (name, fn) in muts
        c2 = deepcopy(cert)
        fn(c2)
        ok = false
        try
            verify_cert(c2)
        catch
            ok = true
        end
        req(ok, "NEGATIVE CONTROL FAILED: $name was accepted!")
        rejected += 1
    end
    return rejected
end

function main()
    cert_path = joinpath(@__DIR__, "c20c_ub_cert.json")
    cert = parse_json_file(cert_path)
    res = verify_cert(cert)
    println("[ENGINE2 PASS] C_20c K=8 verified in Julia BigInt/Rational{BigInt} ($(res.n_intervals) intervals)")
    println("               I_ub_fp = $(res.I_ub_fp) / $(cert["scale"])")
    println("               tail_lb_fp = $(res.tail_lb_fp), min_lb_fp = $(res.min_lb_fp)")

    ref_path = joinpath(dirname(@__DIR__), "refs", "c20c_cert.json")
    if isfile(ref_path)
        ref = parse_json_file(ref_path)
        ref_res = verify_cert(ref; check_claimed=false)
        req(res.C_buser_ub < ref_res.C_buser_ub, "did not beat reference")
        println("[ENGINE2 PASS] Calibration: strictly beats [Iqb2026r] K=5 reference")
    end

    rej = run_negative_controls(cert)
    println("[ENGINE2 PASS] Negative controls: $rej/6 forged certificates strictly rejected")
end

main()
