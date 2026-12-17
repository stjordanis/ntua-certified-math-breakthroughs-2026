#!/usr/bin/env julia
# Engine 2 Independent Zero-Float Pure-Stdlib Julia Verifier for C_47a Lower Bound (WR #54):
#   Centered 2D Square Hardy-Littlewood Maximal Constant C_47a > 1.7074484668471.
#
# Strict Referee-#12B Compliance:
#   - Pure Julia stdlib ONLY (zero third-party packages).
#   - ZERO @assert, ZERO float literals, ZERO Float64/Float32 calls anywhere!
#   - Strict zero-float recursive-descent JSON parser forbidding any '.'/'e'/'E' number tokens.
#   - Exact BigInt / Rational{BigInt} verification of every atom, every periodic box mass
#     (via independent Fenwick tree), every containment & strict mass slack inequality,
#     independent X-sweep and Y-sweep union area, and finite L^1(R^2) tiling/smearing theorem.
#   - 5 built-in forged negative controls (all rejected).

using SHA

function req(cond::Bool, msg::String)
    if !cond
        error("VERIFICATION_FAILED: " * msg)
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
            e = p.s[p.pos]
            p.pos += 1
            if e == 0x22 || e == 0x5c || e == 0x2f
                push!(buf, e)
            elseif e == 0x6e
                push!(buf, 0x0a)
            elseif e == 0x72
                push!(buf, 0x0d)
            elseif e == 0x74
                push!(buf, 0x09)
            else
                error("unsupported JSON escape")
            end
        else
            push!(buf, c)
            p.pos += 1
        end
    end
    error("unterminated JSON string")
end

function parse_int_only!(p::JParser)::BigInt
    start = p.pos
    if p.pos <= p.n && p.s[p.pos] == 0x2d
        p.pos += 1
    end
    req(p.pos <= p.n && p.s[p.pos] >= 0x30 && p.s[p.pos] <= 0x39, "bad JSON number")
    while p.pos <= p.n && p.s[p.pos] >= 0x30 && p.s[p.pos] <= 0x39
        p.pos += 1
    end
    if p.pos <= p.n && (p.s[p.pos] == 0x2e || p.s[p.pos] == 0x65 || p.s[p.pos] == 0x45)
        error("VERIFICATION_FAILED: JSON float forbidden in certificate")
    end
    return parse(BigInt, String(p.s[start:p.pos-1]))
end

function parse_val!(p::JParser)
    skip_ws!(p)
    req(p.pos <= p.n, "unexpected EOF")
    c = p.s[p.pos]
    if c == 0x7b
        p.pos += 1
        d = Dict{String,Any}()
        skip_ws!(p)
        if p.pos <= p.n && p.s[p.pos] == 0x7d
            p.pos += 1
            return d
        end
        while true
            skip_ws!(p)
            k = parse_str!(p)
            skip_ws!(p)
            req(p.pos <= p.n && p.s[p.pos] == 0x3a, "expected ':'")
            p.pos += 1
            v = parse_val!(p)
            req(!haskey(d, k), "duplicate JSON key: " * k)
            d[k] = v
            skip_ws!(p)
            req(p.pos <= p.n, "unterminated object")
            if p.s[p.pos] == 0x2c
                p.pos += 1
            elseif p.s[p.pos] == 0x7d
                p.pos += 1
                return d
            else
                error("expected ',' or '}'")
            end
        end
    elseif c == 0x5b
        p.pos += 1
        arr = Any[]
        skip_ws!(p)
        if p.pos <= p.n && p.s[p.pos] == 0x5d
            p.pos += 1
            return arr
        end
        while true
            push!(arr, parse_val!(p))
            skip_ws!(p)
            req(p.pos <= p.n, "unterminated array")
            if p.s[p.pos] == 0x2c
                p.pos += 1
            elseif p.s[p.pos] == 0x5d
                p.pos += 1
                return arr
            else
                error("expected ',' or ']'")
            end
        end
    elseif c == 0x22
        return parse_str!(p)
    elseif c == 0x2d || (c >= 0x30 && c <= 0x39)
        return parse_int_only!(p)
    elseif c == 0x74
        req(p.pos + 3 <= p.n && String(p.s[p.pos:p.pos+3]) == "true", "bad literal")
        p.pos += 4
        return true
    elseif c == 0x66
        req(p.pos + 4 <= p.n && String(p.s[p.pos:p.pos+4]) == "false", "bad literal")
        p.pos += 5
        return false
    elseif c == 0x6e
        req(p.pos + 3 <= p.n && String(p.s[p.pos:p.pos+3]) == "null", "bad literal")
        p.pos += 4
        return nothing
    else
        error("unexpected JSON char")
    end
end

function parse_json_strict(bytes::Vector{UInt8})
    p = JParser(bytes, 1, length(bytes))
    val = parse_val!(p)
    skip_ws!(p)
    req(p.pos > p.n, "trailing garbage after JSON")
    return val
end

function parse_rat(val, label::String)::Rational{BigInt}
    req(val isa String && !isempty(val), label * ": expected rational string")
    for ch in ('.', 'e', 'E', ' ', '+')
        req(!occursin(ch, val), label * ": forbidden char in rational: " * val)
    end
    idx = findfirst('/', val)
    if idx === nothing
        return parse(BigInt, val) // BigInt(1)
    else
        n = parse(BigInt, val[1:idx-1])
        d = parse(BigInt, val[idx+1:end])
        req(d > 0, label * ": nonpositive denominator")
        return n // d
    end
end

function check_keys(d::Dict{String,Any}, expected::Vector{String}, label::String)
    req(length(d) == length(expected), label * ": key count mismatch")
    for k in expected
        req(haskey(d, k), label * ": missing key " * k)
    end
end

function format_dec_floor(f::Rational{BigInt}, digits::Int)::String
    sc = BigInt(10)^digits
    v = fld(numerator(f) * sc, denominator(f))
    ip = fld(v, sc)
    fp = mod(v, sc)
    return string(ip) * "." * lpad(string(fp), digits, '0')
end

# ---------------------------------------------------------------------------
# Exact BigInt 2D Fenwick Box Mass & Segment-Tree Sweep Area
# ---------------------------------------------------------------------------
function compute_box_masses_bigint(
    boxes::Vector{NTuple{4,BigInt}},
    pts::Vector{NTuple{3,BigInt}},
    X::BigInt,
    Y::BigInt,
)::Vector{BigInt}
    xmin = boxes[1][1]; xmax = boxes[1][2]
    ymin = boxes[1][3]; ymax = boxes[1][4]
    for b in boxes
        if b[1] < xmin; xmin = b[1]; end
        if b[2] > xmax; xmax = b[2]; end
        if b[3] < ymin; ymin = b[3]; end
        if b[4] > ymax; ymax = b[4]; end
    end

    atoms = NTuple{3,BigInt}[]
    for (a, b, m) in pts
        ix0 = -fld(a - xmin, X)
        ix1 = fld(xmax - a, X)
        iy0 = -fld(b - ymin, Y)
        iy1 = fld(ymax - b, Y)
        for ix in ix0:ix1
            ax = a + ix * X
            if ax < xmin || ax > xmax; continue; end
            for iy in iy0:iy1
                ay = b + iy * Y
                if ay < ymin || ay > ymax; continue; end
                push!(atoms, (ax, ay, m))
            end
        end
    end
    sort!(atoms, by = z -> z[1])

    ys_raw = BigInt[z[2] for z in atoms]
    sort!(ys_raw)
    ys = unique(ys_raw)
    ny = length(ys)
    yi = Dict{BigInt,Int}()
    for (i, y) in enumerate(ys)
        yi[y] = i
    end

    bit = zeros(BigInt, ny + 1)
    function fw_add!(idx::Int, v::BigInt)
        i = idx
        while i <= ny
            bit[i] += v
            i += i & -i
        end
    end
    function fw_sum(idx::Int)::BigInt
        s = BigInt(0)
        i = idx
        while i > 0
            s += bit[i]
            i -= i & -i
        end
        return s
    end

    # Events: (x, k, lo, hi, sgn) where lo = searchsortedfirst(ys, y0)-1, hi = searchsortedlast(ys, y1)
    evs = Tuple{BigInt,Int,Int,Int,Int}[]
    sizehint!(evs, 2 * length(boxes))
    for (k, (x0, x1, y0, y1)) in enumerate(boxes)
        lo = searchsortedfirst(ys, y0) - 1
        hi = searchsortedlast(ys, y1)
        push!(evs, (x1, k, lo, hi, 1))
        push!(evs, (x0 - BigInt(1), k, lo, hi, -1))
    end
    sort!(evs, by = e -> e[1])

    res = zeros(BigInt, length(boxes))
    ai = 1
    na = length(atoms)
    for (x, k, lo, hi, sgn) in evs
        while ai <= na && atoms[ai][1] <= x
            fw_add!(yi[atoms[ai][2]], atoms[ai][3])
            ai += 1
        end
        diff = fw_sum(hi) - fw_sum(lo)
        res[k] += sgn == 1 ? diff : -diff
    end
    return res
end

function exact_sweep_area_bigint(rects::Vector{NTuple{4,BigInt}}, swap_xy::Bool)::BigInt
    ys_raw = BigInt[]
    sizehint!(ys_raw, 2 * length(rects))
    for (u, v, s, t) in rects
        if !swap_xy
            push!(ys_raw, s); push!(ys_raw, t)
        else
            push!(ys_raw, u); push!(ys_raw, v)
        end
    end
    sort!(ys_raw)
    ys = unique(ys_raw)
    ny = length(ys) - 1
    req(ny >= 1, "degenerate y coords in sweep")
    ids = Dict{BigInt,Int}()
    for (i, y) in enumerate(ys)
        ids[y] = i
    end

    evs = Tuple{BigInt,Int,Int,Int}[]
    sizehint!(evs, 2 * length(rects))
    for (u, v, s, t) in rects
        if !swap_xy
            push!(evs, (u, ids[s], ids[t], 1))
            push!(evs, (v, ids[s], ids[t], -1))
        else
            push!(evs, (s, ids[u], ids[v], 1))
            push!(evs, (t, ids[u], ids[v], -1))
        end
    end
    sort!(evs, by = e -> e[1])

    cnt = zeros(Int, 4 * ny)
    cov = zeros(BigInt, 4 * ny)

    function upd!(node::Int, l::Int, r::Int, ql::Int, qr::Int, d::Int)
        if ql <= l && r <= qr
            cnt[node] += d
        else
            mid = (l + r) >> 1
            if ql < mid; upd!(node << 1, l, mid, ql, qr, d); end
            if qr > mid; upd!(node << 1 | 1, mid, r, ql, qr, d); end
        end
        req(cnt[node] >= 0, "negative segment cover count")
        if cnt[node] > 0
            cov[node] = ys[r] - ys[l]
        else
            cov[node] = (r - l == 1) ? BigInt(0) : (cov[node << 1] + cov[node << 1 | 1])
        end
    end

    area = BigInt(0)
    old_x = evs[1][1]
    for (x, ql, qr, d) in evs
        if x > old_x
            area += (x - old_x) * cov[1]
            old_x = x
        end
        upd!(1, 1, length(ys), ql, qr, d)
    end
    req(cov[1] == BigInt(0), "unclosed sweep interval")
    return area
end

function verify_cert(cert::Dict{String,Any}; check_summary::Bool=true)
    check_keys(cert, [
        "schema", "format", "constant", "world_record_slot",
        "claim_lower_bound", "claim_decimal_13",
        "finite_parameters", "summary", "measure", "witnesses",
    ], "root")
    req(cert["schema"] == "c47a_lb_exact_rational_witness_v1", "bad schema")
    req(cert["format"] == "c47-witness-rectangles-v1", "bad format")
    req(cert["constant"] == "C_47a", "bad constant")

    claim = parse_rat(cert["claim_lower_bound"], "claim_lower_bound")
    req(claim > 0, "claim <= 0")

    fp = cert["finite_parameters"]
    check_keys(fp, ["N", "h", "epsilon"], "finite_parameters")
    req(fp["N"] isa BigInt && fp["h"] isa BigInt, "N/h must be int")
    N_tile = fp["N"]::BigInt
    h_halo = fp["h"]::BigInt
    eps = parse_rat(fp["epsilon"], "epsilon")
    req(h_halo >= 1 && N_tile > 2 * h_halo && eps > 0 && eps < 1, "bad finite parameters")

    meas = cert["measure"]
    check_keys(meas, ["Px", "Py", "lam", "pts"], "measure")
    Px = parse_rat(meas["Px"], "Px")
    Py = parse_rat(meas["Py"], "Py")
    lam = parse_rat(meas["lam"], "lam")
    req(Px > 0 && Py > 0 && lam == 1, "bad measure header")

    raw_pts = meas["pts"]
    req(raw_pts isa Vector && !isempty(raw_pts), "empty pts")
    den_xy = lcm(denominator(Px), denominator(Py))
    den_m = BigInt(1)
    total_mass = BigInt(0) // BigInt(1)
    seen = Set{Tuple{Rational{BigInt},Rational{BigInt}}}()
    atoms_r = Tuple{Rational{BigInt},Rational{BigInt},Rational{BigInt}}[]
    sizehint!(atoms_r, length(raw_pts))
    for (i, e) in enumerate(raw_pts)
        req(e isa Vector && length(e) == 3, "bad atom")
        ax = parse_rat(e[1], "ax"); ay = parse_rat(e[2], "ay"); am = parse_rat(e[3], "am")
        req(0 <= ax < Px && 0 <= ay < Py && am > 0, "atom out of bounds or nonpositive")
        req(!in((ax, ay), seen), "duplicate atom")
        push!(seen, (ax, ay))
        den_xy = lcm(den_xy, lcm(denominator(ax), denominator(ay)))
        den_m = lcm(den_m, denominator(am))
        total_mass += am
        push!(atoms_r, (ax, ay, am))
    end

    raw_wits = cert["witnesses"]
    req(raw_wits isa Vector && !isempty(raw_wits), "empty witnesses")
    boxes_r = NTuple{4,Rational{BigInt}}[]
    radii_r = Rational{BigInt}[]
    rects_r = NTuple{4,Rational{BigInt}}[]
    sizehint!(boxes_r, length(raw_wits))
    sizehint!(radii_r, length(raw_wits))
    sizehint!(rects_r, length(raw_wits))
    for (i, w) in enumerate(raw_wits)
        check_keys(w, ["box", "radius", "rectangle"], "witness")
        bx = w["box"]; rc = w["rectangle"]
        req(bx isa Vector && length(bx) == 4 && rc isa Vector && length(rc) == 4, "bad witness arrays")
        x0 = parse_rat(bx[1], "x0"); x1 = parse_rat(bx[2], "x1")
        y0 = parse_rat(bx[3], "y0"); y1 = parse_rat(bx[4], "y1")
        r = parse_rat(w["radius"], "r")
        u = parse_rat(rc[1], "u"); v = parse_rat(rc[2], "v")
        s = parse_rat(rc[3], "s"); t = parse_rat(rc[4], "t")
        req(x0 <= x1 && y0 <= y1 && r > 0, "bad box or radius")
        req(0 <= u < v <= Px && 0 <= s < t <= Py, "bad rectangle bounds")
        req(v - r <= x0 && x1 <= u + r && t - r <= y0 && y1 <= s + r, "containment violated")
        for qv in (x0, x1, y0, y1, r, u, v, s, t)
            den_xy = lcm(den_xy, denominator(qv))
        end
        push!(boxes_r, (x0, x1, y0, y1))
        push!(radii_r, r)
        push!(rects_r, (u, v, s, t))
    end

    X_int = numerator(Px * den_xy)
    Y_int = numerator(Py * den_xy)
    pts_int = NTuple{3,BigInt}[(numerator(a * den_xy), numerator(b * den_xy), numerator(m * den_m)) for (a, b, m) in atoms_r]
    boxes_int = NTuple{4,BigInt}[(numerator(b[1]*den_xy), numerator(b[2]*den_xy), numerator(b[3]*den_xy), numerator(b[4]*den_xy)) for b in boxes_r]
    rects_int = NTuple{4,BigInt}[(numerator(rc[1]*den_xy), numerator(rc[2]*den_xy), numerator(rc[3]*den_xy), numerator(rc[4]*den_xy)) for rc in rects_r]

    masses_int = compute_box_masses_bigint(boxes_int, pts_int, X_int, Y_int)

    Rmax = radii_r[1]
    delta_min = (masses_int[1] // den_m) - 4 * radii_r[1] * radii_r[1]
    for i in eachindex(masses_int)
        mf = masses_int[i] // den_m
        r = radii_r[i]
        sl = mf - 4 * r * r
        req(sl > 0, "non-strict witness mass <= 4*r^2")
        if r > Rmax; Rmax = r; end
        if sl < delta_min; delta_min = sl; end
    end

    area_x = exact_sweep_area_bigint(rects_int, false)
    area_y = exact_sweep_area_bigint(rects_int, true)
    req(area_x == area_y, "X-sweep != Y-sweep")
    req(area_x > 0 && area_x <= X_int * Y_int, "area out of bounds")

    union_area = area_x // (den_xy * den_xy)
    q_per = union_area / total_mass
    cap = (Px * Py) / total_mass
    req(q_per <= cap, "q > ceiling")
    req(h_halo * min(Px, Py) > Rmax, "halo guard failed")
    req(4 * (2 * Rmax + 1) * eps < delta_min, "smearing guard failed")

    fin = q_per * (((N_tile - 2 * h_halo)^2) // (N_tile^2))
    req(fin > claim, "overclaimed finite lower bound")

    if check_summary
        sm = cert["summary"]::Dict{String,Any}
        exp_sm_keys = Set{String}([
            "n_atoms", "n_witnesses", "total_mass", "union_area",
            "periodic_ratio_q", "periodic_ratio_decimal_18",
            "fixed_measure_area_ceiling", "Rmax", "delta_min",
            "finite_ratio", "finite_ratio_decimal_18",
        ])
        got_sm_keys = Set{String}(keys(sm))
        req(got_sm_keys == exp_sm_keys, "summary exact keys mismatch")
        req(sm["n_atoms"] == BigInt(length(atoms_r)), "n_atoms mismatch")
        req(sm["n_witnesses"] == BigInt(length(raw_wits)), "n_witnesses mismatch")
        req(parse_rat(sm["total_mass"], "tm") == total_mass, "total_mass mismatch")
        req(parse_rat(sm["union_area"], "ua") == union_area, "union_area mismatch")
        req(parse_rat(sm["periodic_ratio_q"], "q") == q_per, "periodic_ratio_q mismatch")
        req(parse_rat(sm["fixed_measure_area_ceiling"], "cap") == cap, "fixed_measure_area_ceiling mismatch")
        req(parse_rat(sm["Rmax"], "rm") == Rmax, "Rmax mismatch")
        req(parse_rat(sm["delta_min"], "dm") == delta_min, "delta_min mismatch")
        req(parse_rat(sm["finite_ratio"], "fr") == fin, "finite_ratio mismatch")
        req(sm["periodic_ratio_decimal_18"] == format_dec_floor(q_per, 18), "q_dec18 mismatch")
        req(sm["finite_ratio_decimal_18"] == format_dec_floor(fin, 18), "fin_dec18 mismatch")
        req(cert["claim_decimal_13"] == format_dec_floor(claim, 13), "claim_decimal_13 mismatch")
    end

    return (n_atoms=length(atoms_r), n_witnesses=length(raw_wits), q_dec18=format_dec_floor(q_per, 18),
            fin_dec18=format_dec_floor(fin, 18), claim_dec13=format_dec_floor(claim, 13))
end

function run_negative_controls()
    base_json = "{\"schema\":\"c47a_lb_exact_rational_witness_v1\",\"format\":\"c47-witness-rectangles-v1\",\"constant\":\"C_47a\",\"world_record_slot\":\"NC\",\"claim_lower_bound\":\"79/100\",\"claim_decimal_13\":\"0.7900000000000\",\"finite_parameters\":{\"N\":10000,\"h\":2,\"epsilon\":\"1/1000000\"},\"summary\":{},\"measure\":{\"Px\":\"2\",\"Py\":\"2\",\"lam\":\"1\",\"pts\":[[\"0\",\"0\",\"5\"]]},\"witnesses\":[{\"box\":[\"0\",\"0\",\"0\",\"0\"],\"radius\":\"1\",\"rectangle\":[\"0\",\"1\",\"0\",\"1\"]},{\"box\":[\"2\",\"2\",\"0\",\"0\"],\"radius\":\"1\",\"rectangle\":[\"1\",\"2\",\"0\",\"1\"]},{\"box\":[\"0\",\"0\",\"2\",\"2\"],\"radius\":\"1\",\"rectangle\":[\"0\",\"1\",\"1\",\"2\"]},{\"box\":[\"2\",\"2\",\"2\",\"2\"],\"radius\":\"1\",\"rectangle\":[\"1\",\"2\",\"1\",\"2\"]}]}"
    passed = 0
    function expect_rej(name::String, fn)
        ok = false
        try
            fn()
        catch
            ok = true
        end
        req(ok, "Negative control NOT rejected: " * name)
        passed += 1
    end

    # Positive calibration first
    cal = verify_cert(parse_json_strict(Vector{UInt8}(codeunits(base_json))); check_summary=false)
    req(cal.q_dec18 == "0.800000000000000000", "calibration mismatch")

    expect_rej("NC1_json_float", () -> parse_json_strict(Vector{UInt8}(codeunits("{\"a\":1.5}"))))
    expect_rej("NC2_overclaim", () -> begin
        c = parse_json_strict(Vector{UInt8}(codeunits(base_json)))
        c["claim_lower_bound"] = "4/5"
        verify_cert(c; check_summary=false)
    end)
    expect_rej("NC3_nonstrict_4r2", () -> begin
        c = parse_json_strict(Vector{UInt8}(codeunits(base_json)))
        c["measure"]["pts"][1][3] = "4"
        verify_cert(c; check_summary=false)
    end)
    expect_rej("NC4_inflated_rect", () -> begin
        c = parse_json_strict(Vector{UInt8}(codeunits(base_json)))
        c["witnesses"][1]["rectangle"][2] = "101/100"
        verify_cert(c; check_summary=false)
    end)
    expect_rej("NC5_bad_epsilon", () -> begin
        c = parse_json_strict(Vector{UInt8}(codeunits(base_json)))
        c["finite_parameters"]["epsilon"] = "1/10"
        verify_cert(c; check_summary=false)
    end)
    return passed
end

function main()
    t0 = time_ns()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c47a_lb_cert.json")
    raw = read(cert_path)
    sha = bytes2hex(sha256(raw))
    cert = parse_json_strict(raw)
    res = verify_cert(cert; check_summary=true)
    nc = run_negative_controls()
    ms = div(time_ns() - t0, 1000000)
    println("ENGINE2_JULIA_PASS")
    println("  cert_sha256       = ", sha)
    println("  n_atoms           = ", res.n_atoms)
    println("  n_witnesses       = ", res.n_witnesses)
    println("  periodic_ratio_18 = ", res.q_dec18)
    println("  finite_ratio_18   = ", res.fin_dec18)
    println("  claim_lower_13    = > ", res.claim_dec13)
    println("  negative_controls = ", nc, "/5 REJECTED")
    println("  elapsed_ms        = ", ms)
end

main()
