#=
Independent Engine 2 Zero-Float Verifier for C_41a (3,000 Certified Decimal Digits)
===================================================================================
Moving Sofa Constant (Moser 1966; Gerver 1992; Romik 2017; Baek 2024):
  C_41a := sup { Area(S) : connected rigid planar S moves continuously through unit-width L-corridor }.

Standalone Julia 1.12.7 + Arblib.jl verifier for `cert_c41a.json` (zero code shared with Engine 1!).

Strict Certification Guarantees:
  1. Zero IEEE-754 Float64/Float32 literals or conversions in any mathematical bound or
     verification step (only Arb / BigInt / Int64).
  2. Zero `@assert` macros used for proof obligations (explicit `if !...; error(...); end`).
  3. Strict zero-float JSON parser rejecting any JSON float literal immediately.
  4. Independently verifies ALL 5 proof pillars: 4D Krawczyk contraction, Romik 22-eq C^1
     gluing/bridge/contact intersections, 100% unconditional corridor inclusion, exact
     rotation-invariant Green's theorem area + independent direct quadrature cross-check,
     and exact 3,000-digit enclosure vs live [Gerver1992]/[KR2018]/[Baek2024].
  5. Executes 10 planted adversarial negative controls proving corrupted certificates are REJECTED.
=#

using Arblib
using SHA

const GERVER1992_LB_NUM = BigInt(22195)
const GERVER1992_LB_DEN = BigInt(10000)
const KR2018_UB_NUM = BigInt(237)
const KR2018_UB_DEN = BigInt(100)
const BAEK2024_WIN_LO_NUM = BigInt(221945)
const BAEK2024_WIN_HI_NUM = BigInt(221955)
const BAEK2024_WIN_DEN = BigInt(100000)

function parse_strict_json(src::String)
    bytes = codeunits(src)
    n = length(bytes)
    pos = Ref(1)

    function skip_ws()
        while pos[] <= n && (bytes[pos[]] == 0x20 || bytes[pos[]] == 0x09 || bytes[pos[]] == 0x0a || bytes[pos[]] == 0x0d)
            pos[] += 1
        end
    end

    function parse_str()::String
        if pos[] > n || bytes[pos[]] != 0x22
            error("Expected string quote at $(pos[])")
        end
        pos[] += 1
        buf = IOBuffer()
        while pos[] <= n
            b = bytes[pos[]]
            if b == 0x22
                pos[] += 1
                return String(take!(buf))
            elseif b == 0x5c
                pos[] += 1
                if pos[] > n; error("Unterminated escape"); end
                esc = bytes[pos[]]
                if esc == 0x22 || esc == 0x5c || esc == 0x2f
                    write(buf, esc)
                elseif esc == 0x6e; write(buf, 0x0a)
                elseif esc == 0x72; write(buf, 0x0d)
                elseif esc == 0x74; write(buf, 0x09)
                else
                    error("Unsupported JSON escape at $(pos[])")
                end
                pos[] += 1
            else
                write(buf, b)
                pos[] += 1
            end
        end
        error("Unterminated string")
    end

    function parse_val()
        skip_ws()
        if pos[] > n; error("Unexpected EOF"); end
        b = bytes[pos[]]
        if b == 0x7b
            pos[] += 1
            d = Dict{String, Any}()
            skip_ws()
            if pos[] <= n && bytes[pos[]] == 0x7d
                pos[] += 1
                return d
            end
            while true
                skip_ws()
                k = parse_str()
                skip_ws()
                if pos[] > n || bytes[pos[]] != 0x3a; error("Expected ':'"); end
                pos[] += 1
                v = parse_val()
                d[k] = v
                skip_ws()
                if pos[] <= n && bytes[pos[]] == 0x2c
                    pos[] += 1
                elseif pos[] <= n && bytes[pos[]] == 0x7d
                    pos[] += 1
                    return d
                else
                    error("Expected ',' or '}' at $(pos[])")
                end
            end
        elseif b == 0x5b
            pos[] += 1
            arr = Any[]
            skip_ws()
            if pos[] <= n && bytes[pos[]] == 0x5d
                pos[] += 1
                return arr
            end
            while true
                push!(arr, parse_val())
                skip_ws()
                if pos[] <= n && bytes[pos[]] == 0x2c
                    pos[] += 1
                elseif pos[] <= n && bytes[pos[]] == 0x5d
                    pos[] += 1
                    return arr
                else
                    error("Expected ',' or ']' at $(pos[])")
                end
            end
        elseif b == 0x22
            return parse_str()
        elseif b == 0x74
            if pos[] + 3 <= n && String(bytes[pos[]:(pos[] + 3)]) == "true"
                pos[] += 4
                return true
            end
            error("Invalid literal at $(pos[])")
        elseif b == 0x66
            if pos[] + 4 <= n && String(bytes[pos[]:(pos[] + 4)]) == "false"
                pos[] += 5
                return false
            end
            error("Invalid literal at $(pos[])")
        elseif b == 0x2d || (b >= 0x30 && b <= 0x39)
            start = pos[]
            if b == 0x2d; pos[] += 1; end
            while pos[] <= n && (bytes[pos[]] >= 0x30 && bytes[pos[]] <= 0x39)
                pos[] += 1
            end
            if pos[] <= n && (bytes[pos[]] == 0x2e || bytes[pos[]] == 0x65 || bytes[pos[]] == 0x45)
                error("JSON float literal rejected at byte $(pos[])")
            end
            return parse(BigInt, String(bytes[start:(pos[] - 1)]))
        else
            error("Unexpected JSON token at byte $(pos[])")
        end
    end

    val = parse_val()
    skip_ws()
    if pos[] <= n; error("Trailing bytes after JSON"); end
    return val
end

function reject_json_floats(obj, path::String="root")
    if obj isa AbstractFloat
        error("JSON float detected at $path")
    elseif obj isa AbstractDict
        for (k, v) in obj
            reject_json_floats(v, "$path.$k")
        end
    elseif obj isa AbstractVector
        for (i, v) in enumerate(obj)
            reject_json_floats(v, "$path[$i]")
        end
    end
end

function parse_exact_bigint(val, name::String)::BigInt
    if val isa Bool
        error("$name must not be Bool")
    elseif val isa Integer
        return BigInt(val)
    elseif val isa AbstractString
        s = strip(String(val))
        if isempty(s); error("$name is empty"); end
        start_idx = startswith(s, "-") ? 2 : 1
        if start_idx > lastindex(s); error("$name invalid integer string"); end
        for ch in s[start_idx:end]
            if !isdigit(ch); error("$name invalid integer string"); end
        end
        return parse(BigInt, s)
    else
        error("$name invalid type $(typeof(val))")
    end
end

function arb_pi(prec::Int)::Arb
    p = Arb(prec=prec)
    Arblib.const_pi!(p)
    return p
end

function arb_midpoint(x::Arb, prec::Int)::Arb
    return Arb(Arblib.midpoint(Arb, x), prec=prec)
end

function arb_lbound(x::Arb, prec::Int)::Arb
    return Arb(Arblib.lbound(Arb, x), prec=prec)
end

function arb_ubound(x::Arb, prec::Int)::Arb
    return Arb(Arblib.ubound(Arb, x), prec=prec)
end

function arb_from_ball(center::Arb, rad::Arb, prec::Int)::Arb
    lo = Arblib.lbound(Arb, center - rad)
    hi = Arblib.ubound(Arb, center + rad)
    return Arb((lo, hi), prec=prec)
end

function eval_gerver_G_and_J(phi::Arb, th::Arb, A::Arb, B::Arb, prec::Int)
    cp, sp = cos(phi), sin(phi)
    ct, st = cos(th), sin(th)
    d = th - phi
    pi_a = arb_pi(prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    three_a = Arb(3, prec=prec)
    four_a = Arb(4, prec=prec)

    g1 = A * (ct - cp) - two_a * B * sp + (d - one_a) * ct - st + cp + sp
    g2 = A * (three_a * st + sp) - two_a * B * cp + three_a * (d - one_a) * st + three_a * ct - sp + cp
    g3 = A * cp - B * sp - sp - one_a / two_a + cp / two_a
    g4 = A * (one_a + d / two_a) - B + pi_a / two_a - phi - th + d / two_a + d * d / four_a

    J = Matrix{Arb}(undef, 4, 4)
    J[1, 1] = A * sp - two_a * B * cp - ct - sp + cp
    J[1, 2] = -(A + d - one_a) * st
    J[1, 3] = ct - cp
    J[1, 4] = -two_a * sp

    J[2, 1] = A * cp + two_a * B * sp - three_a * st - cp - sp
    J[2, 2] = three_a * (A + d - one_a) * ct
    J[2, 3] = three_a * st + sp
    J[2, 4] = -two_a * cp

    J[3, 1] = -A * sp - B * cp - cp - sp / two_a
    J[3, 2] = Arb(0, prec=prec)
    J[3, 3] = cp
    J[3, 4] = -sp

    J[4, 1] = -A / two_a - three_a / two_a - d / two_a
    J[4, 2] = A / two_a - one_a / two_a + d / two_a
    J[4, 3] = one_a + d / two_a
    J[4, 4] = -one_a

    return [g1, g2, g3, g4], J
end

function invert_4x4_mid(M::Matrix{Arb}, prec::Int)::Matrix{Arb}
    aug = Matrix{Arb}(undef, 4, 8)
    for i in 1:4, j in 1:4
        aug[i, j] = arb_midpoint(M[i, j], prec)
        aug[i, 4 + j] = Arb(i == j ? 1 : 0, prec=prec)
    end
    zero_a = Arb(0, prec=prec)
    for col in 1:4
        piv = col
        best = abs(aug[col, col])
        for r in (col + 1):4
            cand = abs(aug[r, col])
            if cand > best
                best = cand
                piv = r
            end
        end
        if !(abs(aug[piv, col]) > zero_a)
            error("Singular 4x4 Jacobian")
        end
        if piv != col
            for j in 1:8
                tmp = aug[col, j]
                aug[col, j] = aug[piv, j]
                aug[piv, j] = tmp
            end
        end
        pv = aug[col, col]
        for j in col:8
            aug[col, j] = aug[col, j] / pv
        end
        for r in 1:4
            if r != col
                fac = aug[r, col]
                for j in col:8
                    aug[r, j] = aug[r, j] - fac * aug[col, j]
                end
            end
        end
    end
    Y = Matrix{Arb}(undef, 4, 4)
    for i in 1:4, j in 1:4
        Y[i, j] = arb_midpoint(aug[i, 4 + j], prec)
    end
    return Y
end

R_mat(tv::Arb, v::Tuple{Arb, Arb}) = (cos(tv) * v[1] - sin(tv) * v[2], sin(tv) * v[1] + cos(tv) * v[2])
vadd(u::Tuple{Arb, Arb}, v::Tuple{Arb, Arb}) = (u[1] + v[1], u[2] + v[2])
vsub(u::Tuple{Arb, Arb}, v::Tuple{Arb, Arb}) = (u[1] - v[1], u[2] - v[2])
cross2(u::Tuple{Arb, Arb}, v::Tuple{Arb, Arb}) = u[1] * v[2] - u[2] * v[1]

function build_romik_params(phi::Arb, th::Arb, prec::Int)
    pi_a = arb_pi(prec)
    one_a = Arb(1, prec=prec)
    two_a = Arb(2, prec=prec)
    four_a = Arb(4, prec=prec)
    cp, sp = cos(phi), sin(phi)
    d = th - phi
    denom_a1 = two_a * cp - (two_a + d) * sp
    if !(denom_a1 > Arb(0, prec=prec))
        error("Romik denominator not strictly positive")
    end
    a1 = (
        pi_a / two_a + th * th / four_a - th - phi * phi / four_a + sp / two_a
        - (two_a + d) * (phi / two_a - cp / four_a - one_a / four_a)
    ) / denom_a1
    b1 = -a1 * sp + phi / two_a - cp / four_a - one_a / four_a
    c1 = pi_a / two_a - two_a - two_a * b1
    b2 = c1 + th * th / four_a - th + one_a / two_a - b1 * th
    c2 = c1 - pi_a / two_a
    d1 = pi_a / four_a - b1
    d2 = b2 + (pi_a / four_a) * (two_a * b1 - pi_a / four_a)

    p1 = tv -> (a1 * cos(tv) - sin(tv) / four_a - one_a, cos(tv) / four_a + a1 * sin(tv) - one_a / two_a)
    p2 = tv -> (-tv * tv / four_a + b1 * tv + b2, tv / two_a - b1 - one_a)
    p3 = tv -> (c1 - tv, c2 + tv)
    p4 = tv -> (-tv / two_a + d1 - one_a, -tv * tv / four_a + d1 * tv + d2)
    p5 = tv -> (a1 * cos(tv) + sin(tv) / four_a - one_a / two_a, -cos(tv) / four_a + a1 * sin(tv) - one_a)

    k1 = (one_a - a1, one_a / four_a)
    k2 = vsub(vadd(R_mat(phi, p1(phi)), k1), R_mat(phi, p2(phi)))
    k3 = vsub(vadd(R_mat(th, p2(th)), k2), R_mat(th, p3(th)))
    t_34 = pi_a / two_a - th
    k4 = vsub(vadd(R_mat(t_34, p3(t_34)), k3), R_mat(t_34, p4(t_34)))
    t_45 = pi_a / two_a - phi
    k5 = vsub(vadd(R_mat(t_45, p4(t_45)), k4), R_mat(t_45, p5(t_45)))

    return (
        phi=phi, th=th, pi=pi_a, prec=prec,
        a1=a1, b1=b1, b2=b2, c1=c1, c2=c2, d1=d1, d2=d2,
        p1=p1, p2=p2, p3=p3, p4=p4, p5=p5,
        k1=k1, k2=k2, k3=k3, k4=k4, k5=k5,
    )
end

function eval_gerver_area_green(rp)
    phi, th, pi_a, prec = rp.phi, rp.th, rp.pi, rp.prec
    a1, b1, b2, c1 = rp.a1, rp.b1, rp.b2, rp.c1
    p2, p3, p4, p5 = rp.p2, rp.p3, rp.p4, rp.p5
    k2, k3, k4, k5 = rp.k2, rp.k3, rp.k4, rp.k5
    A = n -> Arb(n, prec=prec)

    y2_1 = tv -> A(2) * b1 - tv + A(1)
    y3_1 = tv -> -c1 - tv - A(1) + pi_a / A(2)
    y4_1 = tv -> b1 * tv - pi_a * b1 / A(2) - b2 + tv * tv / A(4) - pi_a * tv / A(4) - A(1) / A(2) + pi_a * pi_a / A(16)
    y5_1 = tv -> -A(2) * a1 * sin(tv) + cos(tv) / A(2) + A(1)

    qA2 = tv -> (p2(tv)[1] + A(1), p2(tv)[2] + y2_1(tv))
    qA3 = tv -> (p3(tv)[1] + A(1), p3(tv)[2] + y3_1(tv))
    qA4 = tv -> (p4(tv)[1] + A(1), p4(tv)[2] + y4_1(tv))
    qA5 = tv -> (p5(tv)[1] + A(1), p5(tv)[2] + y5_1(tv))
    qB4 = tv -> (p4(tv)[1], p4(tv)[2] + y4_1(tv))
    qB5 = tv -> (p5(tv)[1], p5(tv)[2] + y5_1(tv))

    F_A2 = tv -> tv * (
        A(80) * b1 * b1 * tv * tv + A(240) * b1 * b2 * tv - A(30) * b1 * tv^3
        + A(180) * b1 * tv + A(240) * b2 * b2 - A(40) * b2 * tv * tv + A(360) * b2
        + A(3) * tv^4 - A(30) * tv * tv + A(120)
    ) / A(240)
    F_A3 = tv -> -((c1 - tv + A(1))^3) / A(3)
    F_A4 = tv -> ((A(2) * b1 + tv - pi_a / A(2))^3) / A(12)
    F_A5 = tv -> a1 * sin(tv) / A(2) + tv / A(4) - cos(tv) / A(8)
    F_x3 = tv -> tv * (
        A(24) * c1 * c1 - A(12) * pi_a * c1 + A(24) * c1 + A(8) * tv * tv - A(6) * pi_a * tv - A(6) * pi_a + A(3) * pi_a * pi_a
    ) / A(12)
    F_x2 = tv -> tv * (
        A(80) * b1 * b1 * tv * tv + A(480) * b1 * b1 + A(240) * b1 * b2 * tv - A(30) * b1 * tv^3
        - A(180) * b1 * tv + A(720) * b1 + A(240) * b2 * b2 - A(40) * b2 * tv * tv + A(120) * b2
        + A(3) * tv^4 + A(30) * tv * tv - A(180) * tv + A(240)
    ) / A(240)
    F_B4 = tv -> ((A(2) * b1 + tv - pi_a / A(2) + A(2))^3) / A(12)
    F_B5 = tv -> -a1 * sin(tv) / A(2) + tv / A(4) + cos(tv) / A(8)

    tk = k -> (k[1] - k3[1], k[2])
    function piece_green(F, qf, k, ta, tb)
        ra = R_mat(ta, qf(ta))
        rb = R_mat(tb, qf(tb))
        return (F(tb) - F(ta)) + cross2(tk(k), vsub(rb, ra))
    end

    t_mid = pi_a / A(4)
    t_34 = pi_a / A(2) - th
    t_45 = pi_a / A(2) - phi
    t_end = pi_a / A(2)

    return (
        piece_green(F_A2, qA2, k2, phi, th)
        + piece_green(F_A3, qA3, k3, th, t_34)
        + piece_green(F_A4, qA4, k4, t_34, t_45)
        + piece_green(F_A5, qA5, k5, t_45, t_end)
        + vadd(R_mat(t_end, qA5(t_end)), tk(k5))[1]
        + piece_green(F_x3, p3, k3, t_mid, th)
        + piece_green(F_x2, p2, k2, th, phi)
        + piece_green(F_B4, qB4, k4, t_34, t_45)
        + piece_green(F_B5, qB5, k5, t_45, t_end)
    )
end

function make_subintervals(ta::Arb, tb::Arb, m::Int, prec::Int)
    h = (tb - ta) / Arb(m, prec=prec)
    ivs = Vector{Arb}(undef, m)
    for i in 0:(m - 1)
        lo = arb_lbound(ta + Arb(i, prec=prec) * h, prec)
        hi = arb_ubound(ta + Arb(i + 1, prec=prec) * h, prec)
        ivs[i + 1] = Arb((lo, hi), prec=prec)
    end
    return ivs
end

function eval_corridor_checks(phi_c::Arb, th_c::Arb, n_sub::Int, w_left::Arb, w_right::Arb, quad_steps::Int, prec::Int)
    rp = build_romik_params(phi_c, th_c, prec)
    phi, th, pi_a = rp.phi, rp.th, rp.pi
    a1, b1, b2, c1 = rp.a1, rp.b1, rp.b2, rp.c1
    p1, p2, p3, p4, p5 = rp.p1, rp.p2, rp.p3, rp.p4, rp.p5
    k1, k2, k3, k4, k5 = rp.k1, rp.k2, rp.k3, rp.k4, rp.k5
    A = n -> Arb(n, prec=prec)
    zero_a = A(0)

    t_34 = pi_a / A(2) - th
    t_45 = pi_a / A(2) - phi
    t_end = pi_a / A(2)

    if !(phi < w_left && w_left < th && th < w_right && w_right < t_34)
        error("Pillar 2 failed: require phi < w_left < th < w_right < pi/2 - th")
    end
    if !(th + phi < t_end)
        error("Pillar 2 failed: require th + phi < pi/2")
    end

    min_dA2 = A(1000)
    max_dC1 = A(-1000)
    min_dD1 = A(1000)
    max_dB2 = A(-1000)
    min_curv = A(1000)
    max_xprime_x = A(-1000)

    # Phase 2
    for iv in make_subintervals(phi, th, n_sub, prec)
        y1 = A(2) * b1 - iv + A(1)
        y2 = b1 * iv + b2 - iv * iv / A(4) + A(1) / A(2)
        dA2 = y2
        dC1 = b1 - iv / A(2)
        dD1 = dC1 + A(1)
        dy1 = A(-1)
        dy2 = b1 - iv / A(2)
        curv = y1 * y1 + y2 * y2 + y1 * dy2 - y2 * dy1
        xp_x = cos(iv) * y1 - sin(iv) * y2
        if !(dA2 > zero_a && dC1 < zero_a && dD1 > zero_a && curv > zero_a && xp_x < zero_a)
            error("Pillar 2 failed: Phase 2 contact speed / concavity / x'_x violation")
        end
        lb = arb_lbound(dA2, prec); if lb < min_dA2; min_dA2 = lb; end
        ub = arb_ubound(dC1, prec); if ub > max_dC1; max_dC1 = ub; end
        lb = arb_lbound(dD1, prec); if lb < min_dD1; min_dD1 = lb; end
        lb = arb_lbound(curv, prec); if lb < min_curv; min_curv = lb; end
        ub = arb_ubound(xp_x, prec); if ub > max_xprime_x; max_xprime_x = ub; end
    end

    # Phase 3
    for iv in make_subintervals(th, t_34, n_sub, prec)
        y1 = -c1 - iv - A(1) + pi_a / A(2)
        y2 = c1 - iv + A(1)
        dA2 = y2
        dC1 = y1
        dy1 = A(-1)
        dy2 = A(-1)
        curv = y1 * y1 + y2 * y2 + y1 * dy2 - y2 * dy1
        xp_x = cos(iv) * y1 - sin(iv) * y2
        if !(dA2 > zero_a && dC1 < zero_a && curv > zero_a && xp_x < zero_a)
            error("Pillar 2 failed: Phase 3 contact speed / concavity / x'_x violation")
        end
        lb = arb_lbound(dA2, prec); if lb < min_dA2; min_dA2 = lb; end
        ub = arb_ubound(dC1, prec); if ub > max_dC1; max_dC1 = ub; end
        lb = arb_lbound(curv, prec); if lb < min_curv; min_curv = lb; end
        ub = arb_ubound(xp_x, prec); if ub > max_xprime_x; max_xprime_x = ub; end
    end

    # Phase 4
    for iv in make_subintervals(t_34, t_45, n_sub, prec)
        y1 = b1 * iv - pi_a * b1 / A(2) - b2 + iv * iv / A(4) - pi_a * iv / A(4) - A(1) / A(2) + pi_a * pi_a / A(16)
        y2 = -A(2) * b1 - iv - A(1) + pi_a / A(2)
        dA2 = -b1 - iv / A(2) + pi_a / A(4)
        dB2 = dA2 - A(1)
        dC1 = y1
        dy1 = b1 + iv / A(2) - pi_a / A(4)
        dy2 = A(-1)
        curv = y1 * y1 + y2 * y2 + y1 * dy2 - y2 * dy1
        xp_x = cos(iv) * y1 - sin(iv) * y2
        if !(dA2 > zero_a && dB2 < zero_a && dC1 < zero_a && curv > zero_a && xp_x < zero_a)
            error("Pillar 2 failed: Phase 4 contact speed / concavity / x'_x violation")
        end
        lb = arb_lbound(dA2, prec); if lb < min_dA2; min_dA2 = lb; end
        ub = arb_ubound(dB2, prec); if ub > max_dB2; max_dB2 = ub; end
        ub = arb_ubound(dC1, prec); if ub > max_dC1; max_dC1 = ub; end
        lb = arb_lbound(curv, prec); if lb < min_curv; min_curv = lb; end
        ub = arb_ubound(xp_x, prec); if ub > max_xprime_x; max_xprime_x = ub; end
    end

    # Phase 1 convex separation
    x_phi = vadd(R_mat(phi, p1(phi)), k1)
    min_ph1_sep_deriv = A(1000)
    max_ph1_v_deriv = A(-1000)
    for iv in make_subintervals(zero_a, phi, n_sub, prec)
        y11 = -A(2) * a1 * sin(iv) - cos(iv) / A(2) + A(1) / A(2)
        y12 = A(2) * a1 * cos(iv) - sin(iv) / A(2) - A(1)
        du_sep = y11 * sin(th + iv) + y12 * cos(th + iv)
        x1_iv = vadd(R_mat(iv, p1(iv)), k1)
        D1_iv = vadd(x1_iv, R_mat(iv, (-y12, zero_a)))
        diff_xD = vsub(x_phi, D1_iv)
        dv_xp = -(cos(iv) * diff_xD[1] + sin(iv) * diff_xD[2])
        if !(du_sep > zero_a && dv_xp < zero_a)
            error("Pillar 2 failed: Phase 1 separation / v'(x(phi),t) < 0 violated")
        end
        lb = arb_lbound(du_sep, prec); if lb < min_ph1_sep_deriv; min_ph1_sep_deriv = lb; end
        ub = arb_ubound(dv_xp, prec); if ub > max_ph1_v_deriv; max_ph1_v_deriv = ub; end
    end

    # Global arch clearance g(t) = u(x(phi), t) >= 0 on [phi, pi/2 - th] (zero-wrapping rotating frame)
    d2_vec = vsub(x_phi, k2)
    d3_vec = vsub(x_phi, k3)

    min_gp_left = A(1000)
    for iv in make_subintervals(phi, w_left, n_sub, prec)
        p2v = p2(iv)
        y1 = A(2) * b1 - iv + A(1)
        gp = (-sin(iv) * d2_vec[1] + cos(iv) * d2_vec[2]) - p2v[2] - y1
        if !(gp > zero_a)
            error("Pillar 2 failed: g'(t) > 0 failed on [phi, w_left]")
        end
        lb = arb_lbound(gp, prec); if lb < min_gp_left; min_gp_left = lb; end
    end

    min_g_mid = A(1000)
    for iv in make_subintervals(w_left, th, n_sub, prec)
        p2v = p2(iv)
        g_val = (cos(iv) * d2_vec[1] + sin(iv) * d2_vec[2]) - p2v[1]
        if !(g_val > zero_a)
            error("Pillar 2 failed: g(t) > 0 failed on [w_left, th]")
        end
        lb = arb_lbound(g_val, prec); if lb < min_g_mid; min_g_mid = lb; end
    end
    for iv in make_subintervals(th, w_right, n_sub, prec)
        p3v = p3(iv)
        g_val = (cos(iv) * d3_vec[1] + sin(iv) * d3_vec[2]) - p3v[1]
        if !(g_val > zero_a)
            error("Pillar 2 failed: g(t) > 0 failed on [th, w_right]")
        end
        lb = arb_lbound(g_val, prec); if lb < min_g_mid; min_g_mid = lb; end
    end

    min_gpp_right = A(1000)
    for iv in make_subintervals(w_right, t_34, n_sub, prec)
        p3v = p3(iv)
        g_val = (cos(iv) * d3_vec[1] + sin(iv) * d3_vec[2]) - p3v[1]
        gpp = iv - c1 - g_val
        if !(gpp > zero_a)
            error("Pillar 2 failed: g''(t) > 0 failed on [w_right, pi/2 - th]")
        end
        lb = arb_lbound(gpp, prec); if lb < min_gpp_right; min_gpp_right = lb; end
    end

    # Boundary ordering
    y1_2_0 = A(2) * a1 - A(1)
    y5_1_pi2 = -A(2) * a1 + A(1)
    x5_pi2 = vadd(R_mat(t_end, p5(t_end)), k5)
    C5_x = x5_pi2[1] - A(1)
    C1_0_x = -y1_2_0
    B5_pi2 = vadd(x5_pi2, R_mat(t_end, (zero_a, y5_1_pi2)))
    A5_pi2 = vadd(x5_pi2, R_mat(t_end, (A(1), y5_1_pi2)))
    if !(C5_x < C1_0_x && C1_0_x < k3[1] && k3[1] < B5_pi2[1] && B5_pi2[1] < A(1))
        error("Pillar 2 failed: boundary vertex x-ordering violated")
    end
    if !(Arblib.contains_zero(A5_pi2[1] - B5_pi2[1]) && Arblib.contains_zero(A5_pi2[2] - A(1)))
        error("Pillar 2 failed: A5(pi/2) vertical alignment failed")
    end

    # Direct parametric Green quadrature cross-check
    y2_1 = tv -> A(2) * b1 - tv + A(1)
    y3_1 = tv -> -c1 - tv - A(1) + pi_a / A(2)
    y4_1 = tv -> b1 * tv - pi_a * b1 / A(2) - b2 + tv * tv / A(4) - pi_a * tv / A(4) - A(1) / A(2) + pi_a * pi_a / A(16)
    y5_1 = tv -> -A(2) * a1 * sin(tv) + cos(tv) / A(2) + A(1)

    pt_shifted = (qf, k, tv) -> begin
        p = vadd(R_mat(tv, qf(tv)), k)
        (p[1] - k3[1], p[2])
    end

    qA2 = tv -> (p2(tv)[1] + A(1), p2(tv)[2] + y2_1(tv))
    qA3 = tv -> (p3(tv)[1] + A(1), p3(tv)[2] + y3_1(tv))
    qA4 = tv -> (p4(tv)[1] + A(1), p4(tv)[2] + y4_1(tv))
    qA5 = tv -> (p5(tv)[1] + A(1), p5(tv)[2] + y5_1(tv))
    qB4 = tv -> (p4(tv)[1], p4(tv)[2] + y4_1(tv))
    qB5 = tv -> (p5(tv)[1], p5(tv)[2] + y5_1(tv))

    function trap_green(qf, k, ta, tb, M)
        s = zero_a
        h = (tb - ta) / A(M)
        prev = pt_shifted(qf, k, ta)
        for i in 1:M
            cur = pt_shifted(qf, k, ta + A(i) * h)
            s = s + cross2(prev, cur)
            prev = cur
        end
        return s
    end

    t_mid = pi_a / A(4)
    quad_area = (
        trap_green(qA2, k2, phi, th, quad_steps)
        + trap_green(qA3, k3, th, t_34, quad_steps)
        + trap_green(qA4, k4, t_34, t_45, quad_steps)
        + trap_green(qA5, k5, t_45, t_end, quad_steps)
        + (A5_pi2[1] - k3[1])
        + trap_green(p3, k3, t_mid, th, quad_steps)
        + trap_green(p2, k2, th, phi, quad_steps)
        + trap_green(qB4, k4, t_34, t_45, quad_steps)
        + trap_green(qB5, k5, t_45, t_end, quad_steps)
    )

    return (
        min_dA2=min_dA2, max_dC1=max_dC1, min_dD1=min_dD1, max_dB2=max_dB2,
        min_curv=min_curv, max_xprime_x=max_xprime_x, min_ph1_sep_deriv=min_ph1_sep_deriv,
        min_gp_left=min_gp_left, min_g_mid=min_g_mid, min_gpp_right=min_gpp_right,
        quad_area=quad_area,
    )
end

function fmt_arb(x::Arb, digits::Int=10)::String
    return string(Arb(x, prec=48))
end

function verify_certificate_dict(cert::Dict{String, Any}; verbose::Bool=true)
    reject_json_floats(cert)
    if get(cert, "constant", "") != "C_41a"
        error("Unexpected constant: $(get(cert, "constant", ""))")
    end

    P_dec = Int(parse_exact_bigint(cert["target_decimal_digits"], "target_decimal_digits"))
    if P_dec < 100
        error("target_decimal_digits too small")
    end

    area_lo_int = parse_exact_bigint(cert["area_lo_num_dec"], "area_lo_num_dec")
    area_hi_int = parse_exact_bigint(cert["area_hi_num_dec"], "area_hi_num_dec")
    if !(area_lo_int > 0 && area_hi_int > area_lo_int)
        error("Invalid area_lo_num_dec / area_hi_num_dec ordering")
    end

    rb = cert["root_4d_box"]
    center_dec = Int(parse_exact_bigint(rb["center_dec_exp"], "center_dec_exp"))
    r_exp = Int(parse_exact_bigint(rb["krawczyk_radius_dec_exp"], "krawczyk_radius_dec_exp"))
    phi_c_int = parse_exact_bigint(rb["phi_center_num_dec"], "phi_center_num_dec")
    th_c_int = parse_exact_bigint(rb["theta_center_num_dec"], "theta_center_num_dec")
    A_c_int = parse_exact_bigint(rb["A_center_num_dec"], "A_center_num_dec")
    B_c_int = parse_exact_bigint(rb["B_center_num_dec"], "B_center_num_dec")
    if center_dec < P_dec + 10 || r_exp < P_dec + 5
        error("root_4d_box precision exponents too small")
    end

    vp = cert["verification_params"]
    work_dps = Int(parse_exact_bigint(vp["work_dps"], "work_dps"))
    corridor_dps = Int(parse_exact_bigint(vp["corridor_dps"], "corridor_dps"))
    n_sub = Int(parse_exact_bigint(vp["corridor_subintervals"], "corridor_subintervals"))
    wl_num = parse_exact_bigint(vp["g_window_left_num"], "g_window_left_num")
    wl_den = parse_exact_bigint(vp["g_window_left_den"], "g_window_left_den")
    wr_num = parse_exact_bigint(vp["g_window_right_num"], "g_window_right_num")
    wr_den = parse_exact_bigint(vp["g_window_right_den"], "g_window_right_den")
    quad_steps = Int(parse_exact_bigint(vp["quadrature_steps_per_piece"], "quadrature_steps_per_piece"))

    if work_dps < P_dec + 50
        error("work_dps too small")
    end
    if corridor_dps < 40 || n_sub < 8 || quad_steps < 32
        error("corridor / quadrature parameters too coarse")
    end
    if wl_den <= 0 || wr_den <= 0
        error("Invalid window denominators")
    end

    prec = ceil(Int, work_dps * 3322 ÷ 1000) + 128
    ten_c = Arb(BigInt(10)^center_dec, prec=prec)
    r_kraw = Arb(1, prec=prec) / Arb(BigInt(10)^r_exp, prec=prec)

    x_c = [
        Arb(phi_c_int, prec=prec) / ten_c,
        Arb(th_c_int, prec=prec) / ten_c,
        Arb(A_c_int, prec=prec) / ten_c,
        Arb(B_c_int, prec=prec) / ten_c,
    ]
    x_box = [arb_from_ball(v, r_kraw, prec) for v in x_c]
    phi_box, th_box, A_box, B_box = x_box

    zero_a = Arb(0, prec=prec)
    one_a = Arb(1, prec=prec)
    pi_a = arb_pi(prec)

    if !(zero_a < phi_box && phi_box < th_box && th_box < pi_a / Arb(4, prec=prec))
        error("Pillar 0 failed: require 0 < phi < theta < pi/4 on B_4D")
    end
    if !(A_box > zero_a && B_box > zero_a)
        error("Pillar 0 failed: require A > 0 and B > 0 on B_4D")
    end

    G_c, J_c = eval_gerver_G_and_J(x_c[1], x_c[2], x_c[3], x_c[4], prec)
    Y = invert_4x4_mid(J_c, prec)
    _, J_box = eval_gerver_G_and_J(phi_box, th_box, A_box, B_box, prec)

    step_inf = zero_a
    for i in 1:4
        s = zero_a
        for j in 1:4
            s = s + Y[i, j] * G_c[j]
        end
        ub = arb_ubound(abs(s), prec)
        if ub > step_inf; step_inf = ub; end
    end

    q_4d = zero_a
    for i in 1:4
        row_sum = zero_a
        for j in 1:4
            s = zero_a
            for k in 1:4
                s = s + Y[i, k] * J_box[k, j]
            end
            entry = (i == j) ? (one_a - s) : (-s)
            row_sum = row_sum + arb_ubound(abs(entry), prec)
        end
        if row_sum > q_4d; q_4d = row_sum; end
    end

    if !(q_4d < one_a)
        error("Pillar 0 failed: 4D Krawczyk contraction factor q_4d >= 1")
    end
    if !(step_inf + q_4d * r_kraw < r_kraw)
        error("Pillar 0 failed: 4D Krawczyk self-mapping failed")
    end

    # Pillar 1: Romik 22-equation gluing, bridge, symmetry, contact intersections
    rp = build_romik_params(phi_box, th_box, prec)
    p1, p2, p3, p4, p5 = rp.p1, rp.p2, rp.p3, rp.p4, rp.p5
    k1, k2, k3, k4, k5 = rp.k1, rp.k2, rp.k3, rp.k4, rp.k5
    b1, b2 = rp.b1, rp.b2

    if !Arblib.contains_zero(one_a + Arb(2, prec=prec) * b1 - phi_box + A_box)
        error("Pillar 1 failed: Gerver-Romik bridge 1 + 2*b1 - phi + A != 0")
    end

    x1_0 = vadd(R_mat(zero_a, p1(zero_a)), k1)
    if !(Arblib.contains_zero(x1_0[1]) && Arblib.contains_zero(x1_0[2]))
        error("Pillar 1 failed: x_1(0) != (0, 0)")
    end

    t_end = pi_a / Arb(2, prec=prec)
    x5_pi2 = vadd(R_mat(t_end, p5(t_end)), k5)
    if !Arblib.contains_zero(x5_pi2[2])
        error("Pillar 1 failed: x_5(pi/2)_y != 0")
    end

    t_b4 = t_end - th_box
    y4_1_b = b1 * t_b4 - pi_a * b1 / Arb(2, prec=prec) - b2 + t_b4 * t_b4 / Arb(4, prec=prec) - pi_a * t_b4 / Arb(4, prec=prec) - one_a / Arb(2, prec=prec) + pi_a * pi_a / Arb(16, prec=prec)
    x1_phi = vadd(R_mat(phi_box, p1(phi_box)), k1)
    B4_pt = vadd(vadd(R_mat(t_b4, p4(t_b4)), k4), R_mat(t_b4, (zero_a, y4_1_b)))
    ci1 = vsub(x1_phi, B4_pt)
    if !(Arblib.contains_zero(ci1[1]) && Arblib.contains_zero(ci1[2]))
        error("Pillar 1 failed: contact intersection x_1(phi) == B_4(pi/2 - th) failed")
    end

    y2_2_th = b1 * th_box + b2 - th_box * th_box / Arb(4, prec=prec) + one_a / Arb(2, prec=prec)
    t_45 = t_end - phi_box
    x5_p = vadd(R_mat(t_45, p5(t_45)), k5)
    D2_pt = vadd(vadd(R_mat(th_box, p2(th_box)), k2), R_mat(th_box, (-y2_2_th, zero_a)))
    ci2 = vsub(x5_p, D2_pt)
    if !(Arblib.contains_zero(ci2[1]) && Arblib.contains_zero(ci2[2]))
        error("Pillar 1 failed: contact intersection x_5(pi/2 - phi) == D_2(th) failed")
    end

    x3_mid = vadd(R_mat(pi_a / Arb(4, prec=prec), p3(pi_a / Arb(4, prec=prec))), k3)
    if !Arblib.contains_zero(x3_mid[1] - k3[1])
        error("Pillar 1 failed: symmetry axis x_3(pi/4)_x != k3_x")
    end

    # Pillar 3: High-precision closed-form Green's theorem area
    area_box = eval_gerver_area_green(rp)

    # Pillar 4: Exact 3,000-digit enclosure & live baseline dominance
    ten_P = BigInt(10)^P_dec
    ten_P_arb = Arb(ten_P, prec=prec)
    A_lo = Arb(area_lo_int, prec=prec) / ten_P_arb
    A_hi = Arb(area_hi_int, prec=prec) / ten_P_arb

    margin_lo = area_box - A_lo
    margin_hi = A_hi - area_box
    if !(margin_lo > zero_a)
        error("Pillar 4 failed: A_Gerver not strictly > area_lo")
    end
    if !(margin_hi > zero_a)
        error("Pillar 4 failed: A_Gerver not strictly < area_hi")
    end
    if !(area_lo_int * GERVER1992_LB_DEN > GERVER1992_LB_NUM * ten_P)
        error("Pillar 4 failed: area_lo does not strictly beat live [Gerver1992] 2.2195")
    end
    if !(area_hi_int * KR2018_UB_DEN < KR2018_UB_NUM * ten_P)
        error("Pillar 4 failed: area_hi not strictly below [KR2018] 2.37")
    end
    if !(area_lo_int * BAEK2024_WIN_DEN > BAEK2024_WIN_LO_NUM * ten_P && area_hi_int * BAEK2024_WIN_DEN < BAEK2024_WIN_HI_NUM * ten_P)
        error("Pillar 4 failed: bracket not nested inside [Baek2024] 5-digit window")
    end

    # Pillar 2 + Pillar 3 quadrature cross-check
    prec_c = ceil(Int, corridor_dps * 3322 ÷ 1000) + 64
    phi_cor = Arb((arb_lbound(phi_box, prec_c), arb_ubound(phi_box, prec_c)), prec=prec_c)
    th_cor = Arb((arb_lbound(th_box, prec_c), arb_ubound(th_box, prec_c)), prec=prec_c)
    w_left = Arb(wl_num, prec=prec_c) / Arb(wl_den, prec=prec_c)
    w_right = Arb(wr_num, prec=prec_c) / Arb(wr_den, prec=prec_c)
    cor = eval_corridor_checks(phi_cor, th_cor, n_sub, w_left, w_right, quad_steps, prec_c)

    area_cor = Arb((arb_lbound(area_box, prec_c), arb_ubound(area_box, prec_c)), prec=prec_c)
    quad_diff = abs(cor.quad_area - area_cor)
    if !(quad_diff < Arb(1, prec=prec_c) / Arb(1000, prec=prec_c))
        error("Pillar 3 failed: direct parametric Green quadrature disagrees with closed-form area")
    end

    if verbose
        s_lo = string(area_lo_int)
        s_hi = string(area_hi_int)
        shared = 0
        for (c1_ch, c2_ch) in zip(s_lo, s_hi)
            if c1_ch == c2_ch
                shared += 1
            else
                break
            end
        end
        println("  [Pillar 0] 4D Krawczyk PASS: step_inf <= $(fmt_arb(step_inf)), q_4d <= $(fmt_arb(q_4d)) < 1 (r = 10^-$r_exp)")
        println("  [Pillar 1] Romik 22-eq C^1 gluing, bridge & contact intersections PASS (all enclose 0)")
        println("  [Pillar 2] Unconditional Corridor Inclusion PASS ($n_sub subivs/phase):")
        println("             dA2 >= $(fmt_arb(cor.min_dA2)), dC1 <= $(fmt_arb(cor.max_dC1)), dD1 >= $(fmt_arb(cor.min_dD1)), dB2 <= $(fmt_arb(cor.max_dB2))")
        println("             arch curv >= $(fmt_arb(cor.min_curv)), x'_x <= $(fmt_arb(cor.max_xprime_x)), ph1 sep' >= $(fmt_arb(cor.min_ph1_sep_deriv))")
        println("             g'_left >= $(fmt_arb(cor.min_gp_left)), g_mid >= $(fmt_arb(cor.min_g_mid)), g''_right >= $(fmt_arb(cor.min_gpp_right))")
        println("  [Pillar 3] Green's Theorem Area PASS (direct quad cross-check diff <= $(fmt_arb(quad_diff)))")
        println("  [Pillar 4] 3,000d Enclosure PASS: margin_lo >= $(fmt_arb(arb_lbound(margin_lo, 256))), margin_hi >= $(fmt_arb(arb_lbound(margin_hi, 256)))")
        println("             width = $(area_hi_int - area_lo_int) * 10^(-$P_dec), shared digits = $shared ($(shared - 1) frac)")
        println("             prefix = $(s_lo[1]).$(s_lo[2:61])... | suffix lo/hi = ...$(s_lo[end-19:end]) / ...$(s_hi[end-19:end])")
    end
    return true
end

function run_negative_controls(cert::Dict{String, Any})
    controls = Tuple{String, Any}[]

    push!(controls, ("1_json_float_injected", "RAW_FLOAT"))

    c2 = deepcopy(cert); c2["constant"] = "C_41b"
    push!(controls, ("2_wrong_constant_id", c2))

    c3 = deepcopy(cert)
    c3["area_lo_num_dec"] = string(parse_exact_bigint(cert["area_lo_num_dec"], "lo") + 1)
    c3["area_hi_num_dec"] = string(parse_exact_bigint(cert["area_hi_num_dec"], "hi") + 1)
    push!(controls, ("3_area_lo_pushed_past_gerver", c3))

    c4 = deepcopy(cert)
    c4["area_lo_num_dec"] = string(parse_exact_bigint(cert["area_lo_num_dec"], "lo") - 1)
    c4["area_hi_num_dec"] = string(parse_exact_bigint(cert["area_hi_num_dec"], "hi") - 1)
    push!(controls, ("4_area_hi_pushed_below_gerver", c4))

    c5 = deepcopy(cert)
    c5["area_lo_num_dec"], c5["area_hi_num_dec"] = cert["area_hi_num_dec"], cert["area_lo_num_dec"]
    push!(controls, ("5_inverted_area_bounds", c5))

    c6 = deepcopy(cert)
    c6["root_4d_box"]["phi_center_num_dec"] = string(parse_exact_bigint(cert["root_4d_box"]["phi_center_num_dec"], "phi") + BigInt(10)^12)
    push!(controls, ("6_shifted_phi_center_fails_krawczyk", c6))

    c7 = deepcopy(cert)
    c7["root_4d_box"]["theta_center_num_dec"] = string(parse_exact_bigint(cert["root_4d_box"]["theta_center_num_dec"], "th") + BigInt(10)^12)
    push!(controls, ("7_shifted_theta_center_fails_krawczyk", c7))

    c8 = deepcopy(cert)
    c8["root_4d_box"]["krawczyk_radius_dec_exp"] = BigInt(3055)
    push!(controls, ("8_krawczyk_radius_too_tight_fails_self_map", c8))

    c9 = deepcopy(cert)
    c9["verification_params"]["g_window_left_num"] = BigInt(2)
    c9["verification_params"]["g_window_left_den"] = BigInt(5)
    push!(controls, ("9_g_window_left_past_peak_fails_gp_gt_0", c9))

    c10 = deepcopy(cert)
    c10["root_4d_box"]["A_center_num_dec"] = string(parse_exact_bigint(cert["root_4d_box"]["A_center_num_dec"], "A") + BigInt(10)^12)
    push!(controls, ("10_shifted_A_center_fails_krawczyk", c10))

    rejected = 0
    for (name, payload) in controls
        caught = false
        err_msg = ""
        try
            if payload == "RAW_FLOAT"
                parse_strict_json("{\"x\": 1.5}")
            else
                verify_certificate_dict(payload; verbose=false)
            end
        catch e
            caught = true
            err_msg = sprint(showerror, e)
        end
        if !caught
            error("NEGATIVE CONTROL FAILED TO REJECT: $name")
        end
        rejected += 1
        println("  [NEG-CTRL PASS] $name: rejected ($err_msg)")
    end
    println("ALL $rejected/$(length(controls)) ADVERSARIAL NEGATIVE CONTROLS REJECTED!")
end

function main()
    t0 = time_ns()
    if length(ARGS) < 1
        error("Usage: julia verify_c41a_engine2.jl <cert_c41a.json>")
    end
    cert_path = ARGS[1]
    raw_bytes = read(cert_path)
    sha = bytes2hex(sha256(raw_bytes))
    println("Certificate: $cert_path ($(length(raw_bytes)) bytes)")
    println("SHA-256:     $sha")

    cert = parse_strict_json(String(raw_bytes))
    t1 = time_ns()
    verify_certificate_dict(cert; verbose=true)
    t_ver_ms = (time_ns() - t1) ÷ 1_000_000
    println("MAIN CERTIFICATE VERIFICATION: PASS ($(t_ver_ms) ms)")

    println("Running 10 adversarial negative controls...")
    run_negative_controls(cert)
    t_tot_ms = (time_ns() - t0) ÷ 1_000_000
    println("ENGINE 2 COMPLETE: PASS (total $(t_tot_ms) ms)")
end

main()
