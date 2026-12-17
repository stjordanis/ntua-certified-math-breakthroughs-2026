#=
Engine 2 Independent Zero-Float Verifier for WR #64: C_22a UB (Tight Knot Constant).
100% pure stdlib Julia 1.12.7: ZERO using/import, ZERO @assert, ZERO BigFloat, ZERO Float16..64, ZERO float literals.
Strict recursive-descent JSON parser rejecting duplicate keys at any nesting level, decimal/scientific floats, NaN/Inf.
Exact BigInt polynomial construction + all 6 exact BigInt Bernstein geometry checks +
exact scaled-BigInt (SHIFT=192) Fejer-1 quadrature with exact Machin pi, exact alternating Taylor cosines,
and rigorous Rational{BigInt} perturbation bound -> exact Rational{BigInt} check
96 * pi_hi * V_tilde_hi^4 < B^4 * I_lb^3 for B = 8568889/1000000 (< live SOTA [Gu2026] 8.568893*).
12 built-in adversarial negative controls (all must throw CertRejectError).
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
        throw(CertRejectError("Invalid JSON token / non-finite constant rejected"))
    end
end

function parse_strict_json(raw::String)
    bytes = Vector{UInt8}(codeunits(raw))
    sc = JsonScanner(bytes, 1, length(bytes))
    val = parse_json_value!(sc)
    skip_ws!(sc)
    if sc.pos <= sc.len
        throw(CertRejectError("Trailing characters after JSON root"))
    end
    return val
end

const BIG_INT64_MIN = -(BigInt(1) << 63)
const BIG_INT64_MAX = (BigInt(1) << 63) - BigInt(1)

function parse_exact_int(val, name::String, lo::BigInt = BIG_INT64_MIN, hi::BigInt = BIG_INT64_MAX)::Int64
    if !(val isa BigInt)
        throw(CertRejectError("Field " * name * " must be exact integer"))
    end
    if val < lo || val > hi
        throw(CertRejectError("Field " * name * " out of Int64 bounds"))
    end
    return Int64(val)
end

function parse_exact_rat(val, name::String)::Rational{BigInt}
    if !(val isa String) || isempty(val)
        throw(CertRejectError("Field " * name * " must be rational string"))
    end
    for ch in val
        if ch == '.' || ch == 'e' || ch == 'E' || ch == ' '
            throw(CertRejectError("Forbidden char in rational " * name))
        end
    end
    parts = split(val, '/')
    if length(parts) == 1
        try
            return Rational{BigInt}(parse(BigInt, parts[1]), BigInt(1))
        catch
            throw(CertRejectError("Malformed integer rational " * name))
        end
    elseif length(parts) == 2
        try
            n = parse(BigInt, parts[1])
            d = parse(BigInt, parts[2])
            if d <= 0
                throw(CertRejectError("Non-positive denominator in " * name))
            end
            return n // d
        catch err
            err isa CertRejectError && rethrow(err)
            throw(CertRejectError("Malformed fraction " * name))
        end
    end
    throw(CertRejectError("Malformed rational " * name))
end

# =====================================================================
# Exact BigInt Polynomial Algebra & Bernstein Geometry Checks
# =====================================================================
function cheb_u_polys(max_deg::Int)::Vector{Vector{BigInt}}
    polys = Vector{Vector{BigInt}}()
    push!(polys, BigInt[BigInt(1)])
    if max_deg >= 1
        push!(polys, BigInt[BigInt(-1), BigInt(2)])
    end
    for k in 1:(max_deg - 1)
        prev = polys[k + 1]
        prev2 = polys[k]
        cur = fill(BigInt(0), k + 2)
        for i in 1:length(prev)
            c = prev[i]
            cur[i] -= BigInt(2) * c
            cur[i + 1] += BigInt(4) * c
        end
        for i in 1:length(prev2)
            cur[i] -= prev2[i]
        end
        push!(polys, cur)
    end
    return polys
end

function cheb_to_power_1d(coeffs::Vector{BigInt})::Vector{BigInt}
    n = length(coeffs) - 1
    T = cheb_u_polys(n)
    out = fill(BigInt(0), n + 1)
    for k in 0:n
        ck = coeffs[k + 1]
        if ck != 0
            tk = T[k + 1]
            for i in 1:length(tk)
                out[i] += ck * tk[i]
            end
        end
    end
    return out
end

function cheb_to_power_2d(mat::Matrix{BigInt})::Matrix{BigInt}
    nu = size(mat, 1) - 1
    nw = size(mat, 2) - 1
    Tu = cheb_u_polys(nu)
    Tw = cheb_u_polys(nw)
    out = fill(BigInt(0), nu + 1, nw + 1)
    for i in 0:nu
        ti = Tu[i + 1]
        for j in 0:nw
            cij = mat[i + 1, j + 1]
            if cij != 0
                tj = Tw[j + 1]
                for iu in 1:length(ti)
                    vu = ti[iu]
                    if vu != 0
                        cu = cij * vu
                        for iw in 1:length(tj)
                            vw = tj[iw]
                            if vw != 0
                                out[iu, iw] += cu * vw
                            end
                        end
                    end
                end
            end
        end
    end
    return out
end

function p2_trim(A::Matrix{BigInt})::Matrix{BigInt}
    nu = size(A, 1)
    while nu > 1 && all(x -> x == 0, view(A, nu, :))
        nu -= 1
    end
    nw = size(A, 2)
    while nw > 1 && all(x -> x == 0, view(A, 1:nu, nw))
        nw -= 1
    end
    return A[1:nu, 1:nw]
end

function p2_reduce(A::Matrix{BigInt}, d::BigInt)
    g = d
    for v in A
        if v != 0
            g = gcd(g, abs(v))
            if g == 1
                return p2_trim(A), d
            end
        end
    end
    if g > 1
        A = div.(A, g)
        d = div(d, g)
    end
    return p2_trim(A), d
end

function p2_add(A::Matrix{BigInt}, dA::BigInt, B::Matrix{BigInt}, dB::BigInt, sB::Int = 1)
    g = gcd(dA, dB)
    mA = div(dB, g)
    mB = div(dA, g) * BigInt(sB)
    dC = div(dA, g) * dB
    nu = max(size(A, 1), size(B, 1))
    nw = max(size(A, 2), size(B, 2))
    C = fill(BigInt(0), nu, nw)
    for j in 1:size(A, 2), i in 1:size(A, 1)
        v = A[i, j]
        if v != 0
            C[i, j] += v * mA
        end
    end
    for j in 1:size(B, 2), i in 1:size(B, 1)
        v = B[i, j]
        if v != 0
            C[i, j] += v * mB
        end
    end
    return p2_reduce(C, dC)
end

function p2_mul(A::Matrix{BigInt}, dA::BigInt, B::Matrix{BigInt}, dB::BigInt)
    nuA, nwA = size(A)
    nuB, nwB = size(B)
    C = fill(BigInt(0), nuA + nuB - 1, nwA + nwB - 1)
    for j in 1:nwA, i in 1:nuA
        vA = A[i, j]
        if vA != 0
            for q in 1:nwB, p in 1:nuB
                vB = B[p, q]
                if vB != 0
                    C[i + p - 1, j + q - 1] += vA * vB
                end
            end
        end
    end
    return p2_reduce(C, dA * dB)
end

function p2_du(A::Matrix{BigInt}, dA::BigInt)
    nu, nw = size(A)
    if nu <= 1
        return fill(BigInt(0), 1, 1), BigInt(1)
    end
    C = fill(BigInt(0), nu - 1, nw)
    for j in 1:nw, i in 2:nu
        C[i - 1, j] = BigInt(i - 1) * A[i, j]
    end
    return p2_reduce(C, dA)
end

function p2_dw(A::Matrix{BigInt}, dA::BigInt)
    nu, nw = size(A)
    if nw <= 1
        return fill(BigInt(0), 1, 1), BigInt(1)
    end
    C = fill(BigInt(0), nu, nw - 1)
    for j in 2:nw, i in 1:nu
        C[i, j - 1] = BigInt(j - 1) * A[i, j]
    end
    return p2_reduce(C, dA)
end

function p2_div_1_minus_u(A::Matrix{BigInt}, dA::BigInt)
    nu = size(A, 1) - 1
    nw = size(A, 2)
    Q = fill(BigInt(0), max(1, nu), nw)
    for j in 1:nw
        rem = BigInt(0)
        for i in nu:-1:1
            c = A[i + 1, j] - rem
            Q[i, j] = -c
            rem = -c
        end
        if A[1, j] - rem != 0
            throw(CertRejectError("K(u,w) not divisible by (1-u)"))
        end
    end
    return p2_reduce(Q, dA)
end

function big_binom(n::Int, k::Int)::BigInt
    if k < 0 || k > n
        return BigInt(0)
    end
    k2 = min(k, n - k)
    r = BigInt(1)
    for i in 1:k2
        r = div(r * BigInt(n - k2 + i), BigInt(i))
    end
    return r
end

function power_to_bern_2d(A::Matrix{BigInt})::Matrix{BigInt}
    nu = size(A, 1) - 1
    nw = size(A, 2) - 1
    cu = [big_binom(nu, i) for i in 0:nu]
    cw = [big_binom(nw, j) for j in 0:nw]
    lu = BigInt(1)
    for v in cu
        lu = lcm(lu, v)
    end
    lw = BigInt(1)
    for v in cw
        lw = lcm(lw, v)
    end
    tmp = fill(BigInt(0), nu + 1, nw + 1)
    for i in 0:nu
        for k in 0:i
            mk = big_binom(i, k) * div(lu, cu[k + 1])
            if mk != 0
                for l in 1:(nw + 1)
                    v = A[k + 1, l]
                    if v != 0
                        tmp[i + 1, l] += mk * v
                    end
                end
            end
        end
    end
    B = fill(BigInt(0), nu + 1, nw + 1)
    for j in 0:nw
        for l in 0:j
            ml = big_binom(j, l) * div(lw, cw[l + 1])
            if ml != 0
                for i in 1:(nu + 1)
                    v = tmp[i, l + 1]
                    if v != 0
                        B[i, j + 1] += ml * v
                    end
                end
            end
        end
    end
    g = BigInt(0)
    for v in B
        if v != 0
            g = gcd(g, abs(v))
            if g == 1
                return B
            end
        end
    end
    if g > 1
        B = div.(B, g)
    end
    return B
end

function split_1d_exact(vec::AbstractVector{BigInt})
    n = length(vec) - 1
    cur = copy(vec)
    left = Vector{BigInt}(undef, n + 1)
    right = Vector{BigInt}(undef, n + 1)
    left[1] = cur[1] << n
    right[n + 1] = cur[n + 1] << n
    for r in 1:n
        m = n - r + 1
        nxt = Vector{BigInt}(undef, m)
        for i in 1:m
            nxt[i] = cur[i] + cur[i + 1]
        end
        cur = nxt
        sh = n - r
        left[r + 1] = cur[1] << sh
        right[n + 1 - r] = cur[m] << sh
    end
    return left, right
end

function split_u(B::Matrix{BigInt})
    nu, nw = size(B)
    L = Matrix{BigInt}(undef, nu, nw)
    R = Matrix{BigInt}(undef, nu, nw)
    for j in 1:nw
        cl, cr = split_1d_exact(view(B, :, j))
        L[:, j] = cl
        R[:, j] = cr
    end
    return L, R
end

function split_w(B::Matrix{BigInt})
    nu, nw = size(B)
    L = Matrix{BigInt}(undef, nu, nw)
    R = Matrix{BigInt}(undef, nu, nw)
    for i in 1:nu
        rl, rr = split_1d_exact(view(B, i, :))
        L[i, :] = rl
        R[i, :] = rr
    end
    return L, R
end

function bern_positive(B::Matrix{BigInt}, name::String, max_leaves::Int = 8000)::Int
    stack = Tuple{Matrix{BigInt},Int}[(B, 0)]
    leaves = 0
    while !isempty(stack)
        A, dep = pop!(stack)
        if minimum(A) > 0
            leaves += 1
            continue
        end
        nu, nw = size(A)
        if A[1, 1] <= 0 || A[1, nw] <= 0 || A[nu, 1] <= 0 || A[nu, nw] <= 0
            throw(CertRejectError("Bernstein positivity failed for " * name))
        end
        if leaves + length(stack) > max_leaves
            throw(CertRejectError("Bernstein positivity exceeded leaf budget for " * name))
        end
        if nu > 1 && (nw == 1 || dep % 2 == 0)
            L, R = split_u(A)
        else
            L, R = split_w(A)
        end
        push!(stack, (R, dep + 1))
        push!(stack, (L, dep + 1))
    end
    return leaves
end

function bern_separate(B1::Matrix{BigInt}, B2::Matrix{BigInt}, max_leaves::Int = 4000)::Int
    stack = Tuple{Matrix{BigInt},Matrix{BigInt},Int}[(B1, B2, 0)]
    leaves = 0
    while !isempty(stack)
        A1, A2, dep = pop!(stack)
        if minimum(A1) > 0
            leaves += 1
            continue
        end
        if minimum(A2) > 0 || maximum(A2) < 0
            leaves += 1
            continue
        end
        if leaves + length(stack) > max_leaves
            throw(CertRejectError("Bernstein separation(B, U) exceeded leaf budget"))
        end
        if dep % 2 == 0
            L1, R1 = split_u(A1)
            L2, R2 = split_u(A2)
        else
            L1, R1 = split_w(A1)
            L2, R2 = split_w(A2)
        end
        push!(stack, (R1, R2, dep + 1))
        push!(stack, (L1, L2, dep + 1))
    end
    return leaves
end

function sign_changes_1d(vec::Vector{BigInt})::Int
    prev = 0
    changes = 0
    for v in vec
        if v > 0
            if prev < 0
                changes += 1
            end
            prev = 1
        elseif v < 0
            if prev > 0
                changes += 1
            end
            prev = -1
        end
    end
    return changes
end

function bern_unique_root_1d(B_col::Matrix{BigInt}, max_leaves::Int = 2000)::Int
    vec0 = vec(B_col[:, 1])
    if vec0[1] <= 0 || vec0[end] >= 0
        throw(CertRejectError("U(u,0) endpoint signs invalid"))
    end
    stack = Tuple{Vector{BigInt},Int}[(vec0, 0)]
    crossings = 0
    leaves = 0
    while !isempty(stack)
        v, dep = pop!(stack)
        if minimum(v) > 0 || maximum(v) < 0
            leaves += 1
            continue
        end
        if v[1] != 0 && v[end] != 0 && sign_changes_1d(v) == 1
            crossings += 1
            leaves += 1
            continue
        end
        if leaves + length(stack) > max_leaves || dep > 60
            throw(CertRejectError("U(u,0) root isolation failed"))
        end
        L, R = split_1d_exact(v)
        if L[end] == 0
            throw(CertRejectError("U(u,0) hit exact dyadic root at midpoint"))
        end
        push!(stack, (R, dep + 1))
        push!(stack, (L, dep + 1))
    end
    if crossings != 1
        throw(CertRejectError("U(u,0) must have exactly 1 crossing"))
    end
    return crossings
end

# =====================================================================
# Exact Scaled-BigInt Machin Pi & Alternating Taylor Cosine (SHIFT=192)
# =====================================================================
const SHIFT = 192
const SCALE = BigInt(1) << SHIFT

function exact_arctan_inv_bounds(q::Int, shift::Int)
    gshift = shift + 24
    one_g = BigInt(1) << gshift
    s_lo = BigInt(0)
    s_hi = BigInt(0)
    k = 0
    q_big = BigInt(q)
    q2 = q_big * q_big
    q_pow = q_big
    while true
        denom = BigInt(2 * k + 1)
        t_dn = div(one_g, denom * q_pow)
        t_up = t_dn + BigInt(1)
        if k % 2 == 0
            s_lo += t_dn
            s_hi += t_up
        else
            s_lo -= t_up
            s_hi -= t_dn
        end
        if t_dn == 0
            if (k + 1) % 2 == 0
                s_hi += BigInt(1)
            else
                s_lo -= BigInt(1)
            end
            break
        end
        k += 1
        q_pow *= q2
    end
    mask = (BigInt(1) << 24) - BigInt(1)
    return (s_lo >> 24), ((s_hi + mask) >> 24)
end

function exact_pi_bounds(shift::Int = SHIFT)
    a5_lo, a5_hi = exact_arctan_inv_bounds(5, shift + 6)
    a239_lo, a239_hi = exact_arctan_inv_bounds(239, shift + 6)
    pi_lo_g = BigInt(16) * a5_lo - BigInt(4) * a239_hi
    pi_hi_g = BigInt(16) * a5_hi - BigInt(4) * a239_lo
    mask = (BigInt(1) << 6) - BigInt(1)
    return (pi_lo_g >> 6), ((pi_hi_g + mask) >> 6)
end

function eval_cos_tay(x_g::BigInt, gs::Int)
    x2_dn = (x_g * x_g) >> gs
    x2_up = x2_dn + BigInt(1)
    one_g = BigInt(1) << gs
    t_dn = one_g
    t_up = one_g
    sum_dn = one_g
    sum_up = one_g
    n = 1
    while true
        fac_g = BigInt((2 * n - 1) * (2 * n)) << gs
        t_dn_new = div(t_dn * x2_dn, fac_g)
        t_up_new = div(t_up * x2_up + fac_g - BigInt(1), fac_g)
        if n % 2 == 1
            sum_dn -= t_up_new
            sum_up -= t_dn_new
        else
            sum_dn += t_dn_new
            sum_up += t_up_new
        end
        t_dn = t_dn_new
        t_up = t_up_new
        if t_up <= 1 && n % 2 == 0
            sum_dn -= t_up
            break
        end
        n += 1
    end
    return sum_dn, sum_up
end

function exact_cos_rat_pi(m::Int, denom::Int, pi_lo::BigInt, pi_hi::BigInt)
    two_d = 2 * denom
    r = mod(m, two_d)
    if r > denom
        r = two_d - r
    end
    sgn = 1
    if 2 * r > denom
        r = denom - r
        sgn = -1
    end
    if r == 0
        return sgn == 1 ? (SCALE, SCALE) : (-SCALE, -SCALE)
    end
    if 2 * r == denom
        return (BigInt(0), BigInt(0))
    end
    g = 16
    gs = SHIFT + g
    db = BigInt(denom)
    rb = BigInt(r)
    phi_lo = div((rb * pi_lo) << g, db)
    phi_hi = div(((rb * pi_hi) << g) + db - BigInt(1), db)
    c_lo_g, _ = eval_cos_tay(phi_hi, gs)
    _, c_hi_g = eval_cos_tay(phi_lo, gs)
    mask = (BigInt(1) << g) - BigInt(1)
    c_lo = c_lo_g >> g
    c_hi = (c_hi_g + mask) >> g
    return sgn == 1 ? (c_lo, c_hi) : (-c_hi, -c_lo)
end

@inline function fp_mul(a::BigInt, b::BigInt)::BigInt
    p = a * b
    return p >= 0 ? (p >> SHIFT) : -((-p) >> SHIFT)
end

@inline function div_tz(a::BigInt, b::BigInt)::BigInt
    return a >= 0 ? div(a, b) : -div(-a, b)
end

function verify_certificate(cert)
    t0 = time_ns()
    if !(cert isa Dict{String,Any})
        throw(CertRejectError("Root JSON must be object"))
    end
    for k in ("schema_version", "constant_id", "side", "claimed_upper_bound", "parameters", "g_int", "y_int", "q_int", "P_int")
        if !haskey(cert, k)
            throw(CertRejectError("Missing required key: " * k))
        end
    end
    if cert["constant_id"] != "C_22a" || cert["side"] != "upper_bound"
        throw(CertRejectError("Invalid constant_id or side"))
    end
    B_claim = parse_exact_rat(cert["claimed_upper_bound"], "claimed_upper_bound")
    if B_claim <= 0
        throw(CertRejectError("claimed_upper_bound must be positive"))
    end
    gu_sota = BigInt(8568893) // BigInt(1000000)
    if B_claim >= gu_sota
        throw(CertRejectError("claimed_upper_bound does not beat live SOTA [Gu2026]"))
    end

    par = cert["parameters"]
    if !(par isa Dict{String,Any})
        throw(CertRejectError("parameters must be object"))
    end
    d_i64 = parse_exact_int(get(par, "d", nothing), "d", BigInt(1), BIG_INT64_MAX)
    pow_om = Int(parse_exact_int(get(par, "pow_om", nothing), "pow_om", BigInt(1), BigInt(100)))
    degG = Int(parse_exact_int(get(par, "degG", nothing), "degG", BigInt(1), BigInt(64)))
    degYu = Int(parse_exact_int(get(par, "degYu", nothing), "degYu", BigInt(1), BigInt(64)))
    degYw = Int(parse_exact_int(get(par, "degYw", nothing), "degYw", BigInt(1), BigInt(64)))
    degQ = Int(parse_exact_int(get(par, "degQ", nothing), "degQ", BigInt(0), BigInt(64)))
    nP = Int(parse_exact_int(get(par, "nP", nothing), "nP", BigInt(2), BigInt(256)))
    mP = Int(parse_exact_int(get(par, "mP", nothing), "mP", BigInt(2), BigInt(256)))
    Z_i64 = parse_exact_int(get(par, "Z", nothing), "Z", BigInt(1), BIG_INT64_MAX)
    Nu = Int(parse_exact_int(get(par, "Nu_fejer", nothing), "Nu_fejer", BigInt(4), BigInt(4096)))
    if Nu % 2 != 0
        throw(CertRejectError("Nu_fejer must be even, got " * string(Nu)))
    end
    Ns = Int(parse_exact_int(get(par, "Ns_fejer", nothing), "Ns_fejer", BigInt(4), BigInt(4096)))
    d = BigInt(d_i64)
    Z = BigInt(Z_i64)

    g_raw = cert["g_int"]
    q_raw = cert["q_int"]
    y_raw = cert["y_int"]
    P_raw = cert["P_int"]
    if !(g_raw isa Vector) || length(g_raw) != degG + 1
        throw(CertRejectError("g_int length mismatch"))
    end
    if !(q_raw isa Vector) || length(q_raw) != degQ + 1
        throw(CertRejectError("q_int length mismatch"))
    end
    if !(y_raw isa Vector) || length(y_raw) != degYu + 1
        throw(CertRejectError("y_int rows mismatch"))
    end
    if !(P_raw isa Vector) || length(P_raw) != nP
        throw(CertRejectError("P_int rows mismatch"))
    end

    g_int = BigInt[BigInt(parse_exact_int(g_raw[i], "g_int")) for i in 1:(degG + 1)]
    q_int = BigInt[BigInt(parse_exact_int(q_raw[i], "q_int")) for i in 1:(degQ + 1)]
    y_int = Matrix{BigInt}(undef, degYu + 1, degYw + 1)
    for i in 1:(degYu + 1)
        row = y_raw[i]
        if !(row isa Vector) || length(row) != degYw + 1
            throw(CertRejectError("y_int cols mismatch"))
        end
        for j in 1:(degYw + 1)
            y_int[i, j] = BigInt(parse_exact_int(row[j], "y_int"))
        end
    end
    P_int = Matrix{BigInt}(undef, nP, mP)
    for i in 1:nP
        row = P_raw[i]
        if !(row isa Vector) || length(row) != mP
            throw(CertRejectError("P_int cols mismatch"))
        end
        for j in 1:mP
            P_int[i, j] = BigInt(parse_exact_int(row[j], "P_int"))
        end
    end

    # 1. Exact BigInt polynomial construction & divisibility check (1-u) | K
    G_vec = cheb_to_power_1d(g_int)
    G_p, dG = p2_reduce(reshape(G_vec, :, 1), d)
    Q_vec = cheb_to_power_1d(q_int)
    Q_p, dQ = p2_reduce(reshape(Q_vec, :, 1), d)
    om_p = fill(BigInt(1), 1, 1)
    f_om = reshape(BigInt[BigInt(1), BigInt(-1)], 2, 1)
    for _ in 1:pow_om
        om_p, _ = p2_mul(om_p, BigInt(1), f_om, BigInt(1))
    end
    omQ_p, d_omQ = p2_mul(om_p, BigInt(1), Q_p, dQ)
    lam_p, dlam = p2_add(fill(BigInt(1), 1, 1), BigInt(1), omQ_p, d_omQ, -1)
    Y_p, dY = p2_reduce(cheb_to_power_2d(y_int), d)
    p0_p = BigInt[1 2 1; 0 0 0; 3 -2 -1]
    h_p = reshape(BigInt[0, 0, 1, 0, -1], 5, 1)
    hY_p, dhY = p2_mul(h_p, BigInt(1), Y_p, dY)
    p_p, dp = p2_add(p0_p, BigInt(4), hY_p, dhY)
    pu_p, dpu = p2_du(p_p, dp)
    pw_p, dpw = p2_dw(p_p, dp)
    tpw_p, dtpw = p2_mul(BigInt[1 -1], BigInt(2), pw_p, dpw)
    B_p, dB = p2_add(p_p, dp, tpw_p, dtpw, -1)
    lamu_p, dlamu = p2_du(lam_p, dlam)
    u1_p, du1 = p2_mul(reshape(BigInt[2, 0, -3], 3, 1), BigInt(1), p_p, dp)
    u2_p, du2 = p2_mul(reshape(BigInt[0, 1, 0, -1], 4, 1), BigInt(4), pu_p, dpu)
    u12_p, du12 = p2_add(u1_p, du1, u2_p, du2)
    uA_p, duA = p2_mul(lam_p, dlam, u12_p, du12)
    qp_p, dqp = p2_mul(reshape(BigInt[0, 1, 0, -1], 4, 1), BigInt(2), p_p, dp)
    uB_p, duB = p2_mul(qp_p, dqp, lamu_p, dlamu)
    U_p, dU = p2_add(uA_p, duA, uB_p, duB)
    Gu_p, dGu = p2_du(G_p, dG)
    L1_p, dL1 = p2_mul(reshape(BigInt[1, 0, -2], 3, 1), BigInt(1), G_p, dG)
    L2_p, dL2 = p2_mul(reshape(BigInt[0, 1, 0, -1], 4, 1), BigInt(1), Gu_p, dGu)
    L_p, dL = p2_add(L1_p, dL1, L2_p, dL2)
    Gt_p, dGt = p2_mul(G_p, dG, BigInt[1 -1], BigInt(1))
    X1_p, dX1 = p2_mul(Gt_p, dGt, U_p, dU)
    lamL_p, dlamL = p2_mul(lam_p, dlam, L_p, dL)
    wB_p, dwB = p2_mul(BigInt[0 1], BigInt(1), B_p, dB)
    X2_p, dX2 = p2_mul(lamL_p, dlamL, wB_p, dwB)
    X_p, dX = p2_add(X1_p, dX1, X2_p, dX2)
    G2_p, dG2 = p2_mul(G_p, dG, G_p, dG)
    K1_p, dK1 = p2_mul(G2_p, dG2, p_p, dp)
    X2sq_p, dX2sq = p2_mul(X_p, dX, X_p, dX)
    lamB_p, dlamB = p2_mul(lam_p, dlam, B_p, dB)
    lamB2_p, dlamB2 = p2_mul(lamB_p, dlamB, lamB_p, dlamB)
    K3_fac = BigInt[0 0; 0 0; 0 4; 0 0; 0 -4]
    K3_p, dK3 = p2_mul(K3_fac, BigInt(1), lamB2_p, dlamB2)
    K12_p, dK12 = p2_add(K1_p, dK1, X2sq_p, dX2sq, -1)
    K_p, dK = p2_add(K12_p, dK12, K3_p, dK3, -1)
    Kdiv_p, dKdiv = p2_div_1_minus_u(K_p, dK)
    E_p, dE = p2_mul(reshape(BigInt[1, 1], 2, 1), BigInt(1), Kdiv_p, dKdiv)
    W_fac = reshape(BigInt[0, 0, 0, 0, 0, 0, 1, -1, -1, 1], 10, 1)
    W_p, dW = p2_mul(W_fac, BigInt(1), lam_p, dlam)

    # 2. All 6 exact BigInt Bernstein geometry checks
    lG = bern_positive(power_to_bern_2d(G_p), "G")
    llam = bern_positive(power_to_bern_2d(lam_p), "lam")
    lp = bern_positive(power_to_bern_2d(p_p), "p")
    lE = bern_positive(power_to_bern_2d(E_p), "E")
    lBU = bern_separate(power_to_bern_2d(B_p), power_to_bern_2d(U_p))
    nc = bern_unique_root_1d(power_to_bern_2d(reshape(U_p[:, 1], :, 1)))
    t_bern_ms = div(time_ns() - t0, 1_000_000)

    # 3. Exact Fejer-1 degree sufficiency check
    deg_u_E = size(E_p, 1) - 1
    deg_w_E = size(E_p, 2) - 1
    deg_u_W = size(W_p, 1) - 1
    D_u = deg_u_W + 2 * deg_u_E + 6 * (nP - 1)
    D_s = 2 * (1 + 2 * deg_w_E + 6 * (mP - 1))
    if Nu < D_u + 1
        throw(CertRejectError("Nu_fejer insufficient for exact u-degree"))
    end
    if 2 * Ns < D_s + 2
        throw(CertRejectError("2*Ns_fejer insufficient for exact even s-degree"))
    end

    # 4. Exact Machin pi, exact Wallis volume, exact Taylor cosine tables
    pi_lo, pi_hi = exact_pi_bounds(SHIFT)
    pi_lo_r = pi_lo // SCALE
    pi_hi_r = pi_hi // SCALE

    Ja = Rational{BigInt}[BigInt(1) // BigInt(4), BigInt(0) // BigInt(1)]
    Jb = Rational{BigInt}[BigInt(0) // BigInt(1), BigInt(1) // BigInt(3)]
    for k in 2:(size(G_p, 1) + 5)
        fac = BigInt(k - 1) // BigInt(k + 2)
        push!(Ja, fac * Ja[k - 1])
        push!(Jb, fac * Jb[k - 1])
    end
    Va = BigInt(0) // BigInt(1)
    Vb = BigInt(0) // BigInt(1)
    for i in 0:(size(G_p, 1) - 1)
        gi = G_p[i + 1, 1]
        Va += (gi // dG) * Ja[i + 5]
        Vb += (gi // dG) * Jb[i + 5]
    end
    V_tilde_hi = (Va >= 0 ? Va * pi_hi_r : Va * pi_lo_r) + Vb
    if V_tilde_hi <= 0
        throw(CertRejectError("Non-positive V_tilde_hi"))
    end

    cos_u_base = Vector{BigInt}(undef, Nu + 1)
    max_cos_u_err = BigInt(0)
    for m in 0:Nu
        cl, ch = exact_cos_rat_pi(m, 2 * Nu, pi_lo, pi_hi)
        cos_u_base[m + 1] = fld(cl + ch, BigInt(2))
        err = fld(ch - cl + BigInt(1), BigInt(2))
        if err > max_cos_u_err
            max_cos_u_err = err
        end
    end
    function cos_u_idx(m::Int)::BigInt
        r = mod(m, 4 * Nu)
        if r > 2 * Nu
            r = 4 * Nu - r
        end
        return r <= Nu ? cos_u_base[r + 1] : -cos_u_base[2 * Nu - r + 1]
    end

    cos_s_base = Vector{BigInt}(undef, 2 * Ns + 1)
    max_cos_s_err = BigInt(0)
    for m in 0:(2 * Ns)
        cl, ch = exact_cos_rat_pi(m, 4 * Ns, pi_lo, pi_hi)
        cos_s_base[m + 1] = fld(cl + ch, BigInt(2))
        err = fld(ch - cl + BigInt(1), BigInt(2))
        if err > max_cos_s_err
            max_cos_s_err = err
        end
    end
    function cos_s_idx(m::Int)::BigInt
        r = mod(m, 8 * Ns)
        if r > 4 * Ns
            r = 8 * Ns - r
        end
        return r <= 2 * Ns ? cos_s_base[r + 1] : -cos_s_base[4 * Ns - r + 1]
    end

    eps_cos_u = max_cos_u_err // SCALE
    eps_cos_s = max_cos_s_err // SCALE
    ulp = BigInt(1) // SCALE
    ONE_R = BigInt(1) // BigInt(1)
    ZERO_R = BigInt(0) // BigInt(1)

    zu_hat = BigInt[cos_u_idx(2 * i + 1) for i in 0:(Nu - 1)]
    u_hat = BigInt[(SCALE + z) >> 1 for z in zu_hat]
    err_zu = eps_cos_u
    err_u = eps_cos_u // BigInt(2) + ulp

    rmax_u = div(Nu - 1, 2)
    wu_hat = fill(BigInt(0), Nu)
    Nu_b = BigInt(Nu)
    for i in 0:(div(Nu + 1, 2) - 1)
        acc = SCALE
        m_step = 2 * (2 * i + 1)
        for r in 1:rmax_u
            c_val = cos_u_idx(r * m_step)
            den_r = BigInt(4 * r * r - 1)
            acc -= div_tz(BigInt(2) * c_val, den_r)
        end
        w_val = div(acc, Nu_b)
        wu_hat[i + 1] = w_val
        wu_hat[Nu - i] = w_val
    end
    err_wu = (BigInt(2) * eps_cos_u * (BigInt(rmax_u) // BigInt(2 * rmax_u + 1)) + BigInt(rmax_u) * ulp) // Nu_b + ulp
    for i in 1:Nu
        if (wu_hat[i] // SCALE) - err_wu <= 0
            throw(CertRejectError("Non-positive Fejer-1 u-weight"))
        end
    end

    zw_hat = BigInt[cos_s_idx(2 * (2 * j + 1)) for j in 0:(Ns - 1)]
    w_hat = BigInt[(SCALE + z) >> 1 for z in zw_hat]
    err_zw = eps_cos_s
    err_w = eps_cos_s // BigInt(2) + ulp

    rmax_s = Ns - 1
    ws_hat = Vector{BigInt}(undef, Ns)
    Ns_b = BigInt(Ns)
    for j in 0:(Ns - 1)
        acc = SCALE
        m_step = 2 * (2 * j + 1)
        for r in 1:rmax_s
            c_val = cos_s_idx(r * m_step)
            den_r = BigInt(4 * r * r - 1)
            acc -= div_tz(BigInt(2) * c_val, den_r)
        end
        ws_hat[j + 1] = div(acc, Ns_b)
    end
    err_ws = (BigInt(2) * eps_cos_s * (BigInt(rmax_s) // BigInt(2 * rmax_s + 1)) + BigInt(rmax_s) * ulp) // Ns_b + ulp
    for j in 1:Ns
        if (ws_hat[j] // SCALE) - err_ws <= 0
            throw(CertRejectError("Non-positive Fejer-1 s-weight"))
        end
    end

    # 5. Exact Chebyshev tables & derivatives
    half_Nu = div(Nu, 2)
    max_ku = max(degG, degYu, degQ, nP - 1)
    max_kw = max(degYw, mP - 1)
    max_dku = max(degG, degYu, degQ)

    Tu_half = Matrix{BigInt}(undef, max_ku + 1, half_Nu)
    for i in 0:(half_Nu - 1), k in 0:max_ku
        Tu_half[k + 1, i + 1] = cos_u_idx(k * (2 * i + 1))
    end
    Tpu_full = fill(BigInt(0), max_dku + 1, Nu)
    for i in 0:(Nu - 1)
        z = zu_hat[i + 1]
        if max_dku >= 1
            Tpu_full[2, i + 1] = BigInt(2) * SCALE
        end
        for k in 1:(max_dku - 1)
            tk = cos_u_idx(k * (2 * i + 1))
            Tpu_full[k + 2, i + 1] = BigInt(4) * tk + BigInt(2) * fp_mul(z, Tpu_full[k + 1, i + 1]) - Tpu_full[k, i + 1]
        end
    end
    err_Tpu = fill(ZERO_R, max_dku + 1)
    for k in 1:(max_dku - 1)
        err_Tpu[k + 2] = BigInt(4) * eps_cos_u + BigInt(2) * (err_zu * BigInt(2 * k * k) + err_Tpu[k + 1] + ulp) + err_Tpu[k]
    end

    Tw_full = Matrix{BigInt}(undef, max_kw + 1, Ns)
    for j in 0:(Ns - 1), k in 0:max_kw
        Tw_full[k + 1, j + 1] = cos_s_idx(2 * k * (2 * j + 1))
    end
    Tpw_full = fill(BigInt(0), degYw + 1, Ns)
    for j in 0:(Ns - 1)
        z = zw_hat[j + 1]
        if degYw >= 1
            Tpw_full[2, j + 1] = BigInt(2) * SCALE
        end
        for k in 1:(degYw - 1)
            tk = cos_s_idx(2 * k * (2 * j + 1))
            Tpw_full[k + 2, j + 1] = BigInt(4) * tk + BigInt(2) * fp_mul(z, Tpw_full[k + 1, j + 1]) - Tpw_full[k, j + 1]
        end
    end
    err_Tpw = fill(ZERO_R, degYw + 1)
    for k in 1:(degYw - 1)
        err_Tpw[k + 2] = BigInt(4) * eps_cos_s + BigInt(2) * (err_zw * BigInt(2 * k * k) + err_Tpw[k + 1] + ulp) + err_Tpw[k]
    end

    # 6. Pre-contract M_uP (mP x Nu) using even/odd symmetry
    M_uP = Matrix{BigInt}(undef, mP, Nu)
    for i in 1:half_Nu
        i_sym = Nu + 1 - i
        for b in 1:mP
            se = BigInt(0)
            so = BigInt(0)
            for a in 1:2:nP
                se += Tu_half[a, i] * P_int[a, b]
            end
            for a in 2:2:nP
                so += Tu_half[a, i] * P_int[a, b]
            end
            M_uP[b, i] = div_tz(se + so, Z)
            M_uP[b, i_sym] = div_tz(se - so, Z)
        end
    end

    # 7. 1D arrays along u
    G_arr = Vector{BigInt}(undef, Nu)
    Gu_arr = Vector{BigInt}(undef, Nu)
    lam_arr = Vector{BigInt}(undef, Nu)
    lamu_arr = Vector{BigInt}(undef, Nu)
    W_arr = Vector{BigInt}(undef, Nu)
    Y_u_arr = Matrix{BigInt}(undef, degYw + 1, Nu)
    Yu_u_arr = Matrix{BigInt}(undef, degYw + 1, Nu)
    tu_buf = Vector{BigInt}(undef, max_dku + 1)
    for i in 1:Nu
        if i <= half_Nu
            for k in 1:(max_dku + 1)
                tu_buf[k] = Tu_half[k, i]
            end
        else
            src_i = Nu + 1 - i
            for k in 1:(max_dku + 1)
                tu_buf[k] = (k % 2 == 1) ? Tu_half[k, src_i] : -Tu_half[k, src_i]
            end
        end
        gs = BigInt(0); gus = BigInt(0)
        for k in 1:(degG + 1)
            gs += g_int[k] * tu_buf[k]
            gus += g_int[k] * Tpu_full[k, i]
        end
        G_arr[i] = div_tz(gs, d)
        Gu_arr[i] = div_tz(gus, d)
        qs = BigInt(0); qus = BigInt(0)
        for k in 1:(degQ + 1)
            qs += q_int[k] * tu_buf[k]
            qus += q_int[k] * Tpu_full[k, i]
        end
        Qv = div_tz(qs, d)
        Quv = div_tz(qus, d)
        u_v = u_hat[i]
        om = SCALE - u_v
        om_m1 = SCALE
        for _ in 1:(pow_om - 1)
            om_m1 = fp_mul(om_m1, om)
        end
        om_p = fp_mul(om_m1, om)
        lam_v = SCALE - fp_mul(om_p, Qv)
        lamu_v = BigInt(pow_om) * fp_mul(om_m1, Qv) - fp_mul(om_p, Quv)
        lam_arr[i] = lam_v
        lamu_arr[i] = lamu_v
        u2 = fp_mul(u_v, u_v)
        u6 = fp_mul(fp_mul(u2, u2), u2)
        om2 = fp_mul(om, om)
        W_arr[i] = fp_mul(fp_mul(fp_mul(u6, om2), SCALE + u_v), lam_v)
        for jw in 1:(degYw + 1)
            sy = BigInt(0); syu = BigInt(0)
            for ku in 1:(degYu + 1)
                sy += y_int[ku, jw] * tu_buf[ku]
                syu += y_int[ku, jw] * Tpu_full[ku, i]
            end
            Y_u_arr[jw, i] = div_tz(sy, d)
            Yu_u_arr[jw, i] = div_tz(syu, d)
        end
    end

    ws_1mw = BigInt[fp_mul(ws_hat[j], SCALE - w_hat[j]) for j in 1:Ns]
    omw_arr = BigInt[SCALE - w_hat[j] for j in 1:Ns]
    opw_arr = BigInt[SCALE + w_hat[j] for j in 1:Ns]
    opw2_q4 = BigInt[fp_mul(opw_arr[j], opw_arr[j]) >> 2 for j in 1:Ns]
    opw_h2 = BigInt[opw_arr[j] >> 1 for j in 1:Ns]

    # 8. Main Fejer-1 double quadrature sum using in-place Base.GMP.MPZ scratch (zero inner-loop heap churn -> < 500 MB RSS!)
    I_acc = BigInt(0)
    max_E_hat = BigInt(0)
    max_P_hat = BigInt(0)
    max_W_hat = maximum(abs, W_arr)
    p_raw = BigInt(0)
    tmp_p = BigInt(0)
    Yv_r = BigInt(0); Yuv_r = BigInt(0); Ywv_r = BigInt(0)
    for i in 1:Nu
        if (i & 63) == 0
            GC.gc(false)
        end
        u_v = u_hat[i]
        om = SCALE - u_v
        opu = SCALE + u_v
        r_v = fp_mul(u_v, u_v)
        omr = SCALE - r_v
        h_v = fp_mul(r_v, omr)
        q_v = fp_mul(u_v, omr)
        two_u = u_v << 1
        u2_4u3 = two_u - (fp_mul(r_v, u_v) << 2)
        Gv = G_arr[i]
        G2v = fp_mul(Gv, Gv)
        Guv = Gu_arr[i]
        lamv = lam_arr[i]
        lamuv = lamu_arr[i]
        Lv = fp_mul(SCALE - (r_v << 1), Gv) + fp_mul(q_v, Guv)
        lamL = fp_mul(lamv, Lv)
        c_p_U = fp_mul(lamv, BigInt(2) * SCALE - BigInt(3) * r_v) + (fp_mul(q_v, lamuv) >> 1)
        c_pu_U = fp_mul(lamv, q_v) >> 2
        wu_W = fp_mul(wu_hat[i], W_arr[i])
        row_acc = BigInt(0)
        for j in 1:Ns
            Base.GMP.MPZ.set_si!(p_raw, 0)
            for b in 1:mP
                Base.GMP.MPZ.mul!(tmp_p, M_uP[b, i], Tw_full[b, j])
                Base.GMP.MPZ.add!(p_raw, tmp_p)
            end
            Pv = p_raw >= 0 ? (p_raw >> SHIFT) : -((-p_raw) >> SHIFT)
            apv = abs(Pv)
            if apv > max_P_hat
                max_P_hat = apv
            end
            Base.GMP.MPZ.set_si!(Yv_r, 0)
            Base.GMP.MPZ.set_si!(Yuv_r, 0)
            Base.GMP.MPZ.set_si!(Ywv_r, 0)
            for jw in 1:(degYw + 1)
                twy = Tw_full[jw, j]
                Base.GMP.MPZ.mul!(tmp_p, Y_u_arr[jw, i], twy); Base.GMP.MPZ.add!(Yv_r, tmp_p)
                Base.GMP.MPZ.mul!(tmp_p, Yu_u_arr[jw, i], twy); Base.GMP.MPZ.add!(Yuv_r, tmp_p)
                Base.GMP.MPZ.mul!(tmp_p, Y_u_arr[jw, i], Tpw_full[jw, j]); Base.GMP.MPZ.add!(Ywv_r, tmp_p)
            end
            Yv = Yv_r >= 0 ? (Yv_r >> SHIFT) : -((-Yv_r) >> SHIFT)
            Yuv = Yuv_r >= 0 ? (Yuv_r >> SHIFT) : -((-Yuv_r) >> SHIFT)
            Ywv = Ywv_r >= 0 ? (Ywv_r >> SHIFT) : -((-Ywv_r) >> SHIFT)

            wv = w_hat[j]
            tv = omw_arr[j]
            pv = fp_mul(omr, opw2_q4[j]) + r_v + fp_mul(h_v, Yv)
            puv = fp_mul(two_u, SCALE - opw2_q4[j]) + fp_mul(u2_4u3, Yv) + fp_mul(h_v, Yuv)
            pwv = fp_mul(omr, opw_h2[j]) + fp_mul(h_v, Ywv)
            Bv = pv - (fp_mul(tv, pwv) >> 1)
            Uv = fp_mul(c_p_U, pv) + fp_mul(c_pu_U, puv)
            Xv = fp_mul(fp_mul(Gv, tv), Uv) + fp_mul(fp_mul(lamL, wv), Bv)
            lamB = fp_mul(lamv, Bv)
            K3v = fp_mul(fp_mul(h_v << 2, wv), fp_mul(lamB, lamB))
            Kv = fp_mul(G2v, pv) - fp_mul(Xv, Xv) - K3v
            Ev = div_tz(Kv * opu, om)
            aev = abs(Ev)
            if aev > max_E_hat
                max_E_hat = aev
            end

            P2 = fp_mul(Pv, Pv)
            EP2 = fp_mul(Ev, P2)
            EP3 = fp_mul(EP2, Pv)
            fv = BigInt(3) * EP2 - fp_mul(EP3, EP3)
            row_acc += fp_mul(ws_1mw[j], fv)
        end
        I_acc += fp_mul(wu_W, row_acc)
    end

    # 9. Rigorous exact Rational{BigInt} perturbation bound
    b_mul(mA, eA, mB, eB) = (mA * mB, mA * eB + mB * eA + eA * eB + ulp)

    M_G = sum(abs, g_int) // d
    e_G = M_G * eps_cos_u + ulp
    M_Gu = sum(abs(g_int[k + 1]) * BigInt(2 * k * k) for k in 0:degG) // d
    e_Gu = sum((abs(g_int[k + 1]) // d) * err_Tpu[k + 1] for k in 0:degG) + ulp

    M_Q = sum(abs, q_int) // d
    e_Q = M_Q * eps_cos_u + ulp
    M_Qu = sum(abs(q_int[k + 1]) * BigInt(2 * k * k) for k in 0:degQ) // d
    e_Qu = sum((abs(q_int[k + 1]) // d) * err_Tpu[k + 1] for k in 0:degQ) + ulp

    M_om_m1, e_om_m1 = ONE_R, ZERO_R
    for _ in 1:(pow_om - 1)
        M_om_m1, e_om_m1 = b_mul(M_om_m1, e_om_m1, ONE_R, err_u)
    end
    M_om_p, e_om_p = b_mul(M_om_m1, e_om_m1, ONE_R, err_u)
    M_omQ, e_omQ = b_mul(M_om_p, e_om_p, M_Q, e_Q)
    M_lam = ONE_R + M_omQ
    e_lam = e_omQ

    M_t1, e_t1 = b_mul(M_om_m1, e_om_m1, M_Q, e_Q)
    M_t2, e_t2 = b_mul(M_om_p, e_om_p, M_Qu, e_Qu)
    M_lamu = BigInt(pow_om) * M_t1 + M_t2
    e_lamu = BigInt(pow_om) * e_t1 + e_t2

    M_u2, e_u2 = b_mul(ONE_R, err_u, ONE_R, err_u)
    M_u4, e_u4 = b_mul(M_u2, e_u2, M_u2, e_u2)
    M_u6, e_u6 = b_mul(M_u4, e_u4, M_u2, e_u2)
    M_om2, e_om2 = b_mul(ONE_R, err_u, ONE_R, err_u)
    M_u6o2, e_u6o2 = b_mul(M_u6, e_u6, M_om2, e_om2)
    M_u6o2p, e_u6o2p = b_mul(M_u6o2, e_u6o2, BigInt(2) // BigInt(1), err_u)
    M_W, e_W = b_mul(M_u6o2p, e_u6o2p, M_lam, e_lam)

    M_Y_row = [sum(abs(y_int[ku, jw]) for ku in 1:(degYu + 1)) // d for jw in 1:(degYw + 1)]
    e_Y_row = [m * eps_cos_u + ulp for m in M_Y_row]
    M_Y = sum(M_Y_row)
    e_Y = sum(M_Y_row[jw] * eps_cos_s + e_Y_row[jw] * (ONE_R + eps_cos_s) for jw in 1:(degYw + 1)) + ulp

    M_Yu_row = [sum(abs(y_int[ku + 1, jw]) * BigInt(2 * ku * ku) for ku in 0:degYu) // d for jw in 1:(degYw + 1)]
    e_Yu_row = [sum((abs(y_int[ku + 1, jw]) // d) * err_Tpu[ku + 1] for ku in 0:degYu) + ulp for jw in 1:(degYw + 1)]
    M_Yu = sum(M_Yu_row)
    e_Yu = sum(M_Yu_row[jw] * eps_cos_s + e_Yu_row[jw] * (ONE_R + eps_cos_s) for jw in 1:(degYw + 1)) + ulp

    M_Yw = sum(M_Y_row[jw + 1] * BigInt(2 * jw * jw) for jw in 0:degYw)
    e_Yw = sum(M_Y_row[jw + 1] * err_Tpw[jw + 1] + e_Y_row[jw + 1] * (BigInt(2 * jw * jw) + err_Tpw[jw + 1]) for jw in 0:degYw) + ulp

    M_r, e_r = M_u2, e_u2
    M_h, e_h = b_mul(M_r, e_r, ONE_R, e_r)
    M_qv, e_qv = b_mul(ONE_R, err_u, ONE_R, e_r)
    M_opw2, e_opw2 = b_mul(BigInt(2) // BigInt(1), err_w, BigInt(2) // BigInt(1), err_w)
    M_opw2_4, e_opw2_4 = M_opw2 // BigInt(4), e_opw2 // BigInt(4) + ulp
    M_opw_2, e_opw_2 = ONE_R, err_w // BigInt(2) + ulp

    M_p1, e_p1 = b_mul(ONE_R, e_r, M_opw2_4, e_opw2_4)
    M_p2, e_p2 = b_mul(M_h, e_h, M_Y, e_Y)
    M_p = M_p1 + ONE_R + M_p2
    e_p = e_p1 + e_r + e_p2

    M_u3, e_u3 = b_mul(M_r, e_r, ONE_R, err_u)
    M_u24u3, e_u24u3 = (BigInt(2) // BigInt(1)) + BigInt(4) * M_u3, BigInt(2) * err_u + BigInt(4) * e_u3
    M_pu1, e_pu1 = b_mul(BigInt(2) // BigInt(1), BigInt(2) * err_u, ONE_R + M_opw2_4, e_opw2_4)
    M_pu2, e_pu2 = b_mul(M_u24u3, e_u24u3, M_Y, e_Y)
    M_pu3, e_pu3 = b_mul(M_h, e_h, M_Yu, e_Yu)
    M_pu = M_pu1 + M_pu2 + M_pu3
    e_pu = e_pu1 + e_pu2 + e_pu3

    M_pw1, e_pw1 = b_mul(ONE_R, e_r, M_opw_2, e_opw_2)
    M_pw2, e_pw2 = b_mul(M_h, e_h, M_Yw, e_Yw)
    M_pw = M_pw1 + M_pw2
    e_pw = e_pw1 + e_pw2

    M_tpw, e_tpw = b_mul(ONE_R, err_w, M_pw, e_pw)
    M_B = M_p + M_tpw // BigInt(2)
    e_B = e_p + e_tpw // BigInt(2) + ulp

    M_cp1, e_cp1 = b_mul(M_lam, e_lam, BigInt(5) // BigInt(1), BigInt(3) * e_r)
    M_cp2, e_cp2 = b_mul(M_qv, e_qv, M_lamu, e_lamu)
    M_cpU = M_cp1 + M_cp2 // BigInt(2)
    e_cpU = e_cp1 + e_cp2 // BigInt(2) + ulp
    M_cpuU_raw, e_cpuU_raw = b_mul(M_lam, e_lam, M_qv, e_qv)
    M_cpuU, e_cpuU = M_cpuU_raw // BigInt(4), e_cpuU_raw // BigInt(4) + ulp
    M_U1, e_U1 = b_mul(M_cpU, e_cpU, M_p, e_p)
    M_U2, e_U2 = b_mul(M_cpuU, e_cpuU, M_pu, e_pu)
    M_U, e_U = M_U1 + M_U2, e_U1 + e_U2

    M_L1, e_L1 = b_mul(BigInt(3) // BigInt(1), BigInt(2) * e_r, M_G, e_G)
    M_L2, e_L2 = b_mul(M_qv, e_qv, M_Gu, e_Gu)
    M_L, e_L = M_L1 + M_L2, e_L1 + e_L2
    M_lamL, e_lamL = b_mul(M_lam, e_lam, M_L, e_L)

    M_Gt, e_Gt = b_mul(M_G, e_G, ONE_R, err_w)
    M_X1, e_X1 = b_mul(M_Gt, e_Gt, M_U, e_U)
    M_lLw, e_lLw = b_mul(M_lamL, e_lamL, ONE_R, err_w)
    M_X2, e_X2 = b_mul(M_lLw, e_lLw, M_B, e_B)
    M_X, e_X = M_X1 + M_X2, e_X1 + e_X2

    M_G2, e_G2 = b_mul(M_G, e_G, M_G, e_G)
    M_K1, e_K1 = b_mul(M_G2, e_G2, M_p, e_p)
    M_K2, e_K2 = b_mul(M_X, e_X, M_X, e_X)
    M_lB, e_lB = b_mul(M_lam, e_lam, M_B, e_B)
    M_lB2, e_lB2 = b_mul(M_lB, e_lB, M_lB, e_lB)
    M_4hw, e_4hw = b_mul(BigInt(4) * M_h, BigInt(4) * e_h, ONE_R, err_w)
    M_K3, e_K3 = b_mul(M_4hw, e_4hw, M_lB2, e_lB2)
    M_K, e_K = M_K1 + M_K2 + M_K3, e_K1 + e_K2 + e_K3

    min_om = minimum(((SCALE - u_hat[i]) // SCALE) - err_u for i in 1:Nu)
    if min_om <= 0
        throw(CertRejectError("Node u_i too close to 1"))
    end
    om_safe = min_om - err_u
    if om_safe <= 0
        throw(CertRejectError("min_om <= err_u"))
    end
    e_E = (BigInt(2) * e_K + M_K * err_u + e_K * err_u) // om_safe + (BigInt(2) * M_K * err_u) // (min_om * om_safe) + ulp

    M_P_col = [sum(abs(P_int[a, b]) for a in 1:nP) // Z for b in 1:mP]
    e_P_col = [m * eps_cos_u + ulp for m in M_P_col]
    e_P = sum(M_P_col[b] * eps_cos_s + e_P_col[b] * (ONE_R + eps_cos_s) for b in 1:mP) + ulp

    H_E = (max_E_hat // SCALE) + e_E
    H_P = (max_P_hat // SCALE) + e_P
    H_W = (max_W_hat // SCALE) + e_W

    M_P2, e_P2 = b_mul(H_P, e_P, H_P, e_P)
    M_EP2, e_EP2 = b_mul(H_E, e_E, M_P2, e_P2)
    M_EP3, e_EP3 = b_mul(M_EP2, e_EP2, H_P, e_P)
    M_EP6, e_EP6 = b_mul(M_EP3, e_EP3, M_EP3, e_EP3)
    M_F = BigInt(3) * M_EP2 + M_EP6
    e_F = BigInt(3) * e_EP2 + e_EP6

    sum_wu_hat = sum(wu_hat) // SCALE
    sum_ws_hat = sum(ws_hat) // SCALE
    e_ws_1mw_tot = Ns_b * (err_ws + err_ws * err_w + ulp) + sum_ws_hat * err_w
    M_row = sum_ws_hat * M_F + e_ws_1mw_tot * M_F
    e_row = sum_ws_hat * e_F + e_ws_1mw_tot * (M_F + e_F) + Ns_b * ulp

    e_wuW_tot = sum_wu_hat * e_W + Nu_b * (err_wu * (H_W + e_W) + ulp)
    M_wuW_tot = sum_wu_hat * H_W
    err_I_total = M_wuW_tot * e_row + e_wuW_tot * (M_row + e_row) + Nu_b * ulp

    I_mid = I_acc // SCALE
    I_lb = I_mid - err_I_total
    if I_lb <= 0
        throw(CertRejectError("Certified helicity lower bound I_lb <= 0"))
    end

    lhs = BigInt(96) * pi_hi_r * (V_tilde_hi ^ 4)
    rhs = (B_claim ^ 4) * (I_lb ^ 3)
    if !(lhs < rhs)
        throw(CertRejectError("Claimed upper bound NOT certified: lhs >= rhs"))
    end

    # Exact 10-decimal-digit upper bound via pure BigInt ceiling isqrt
    r4 = lhs // (I_lb ^ 3)
    ten40 = BigInt(10) ^ 40
    r4_sc = div(numerator(r4) * ten40 + denominator(r4) - BigInt(1), denominator(r4))
    r2_sc = isqrt(r4_sc - BigInt(1)) + BigInt(1)
    r1_sc = isqrt(r2_sc - BigInt(1)) + BigInt(1)
    ip, fp = divrem(r1_sc, BigInt(10) ^ 10)
    rat_str = string(ip) * "." * lpad(string(fp), 10, '0')
    tot_ms = div(time_ns() - t0, 1_000_000)

    return Dict(
        "claimed_upper_bound" => string(numerator(B_claim)) * "/" * string(denominator(B_claim)),
        "certified_ratio_ub_10dp" => rat_str,
        "leaves" => (lG, llam, lp, lE, lBU, nc),
        "degrees" => (D_u, D_s, Nu, Ns),
        "bern_ms" => t_bern_ms,
        "total_ms" => tot_ms,
    )
end

function run_negative_controls(cert::Dict{String,Any})
    passed = 0
    total = 0

    function expect_reject_str(name::String, bad_raw::String)
        total += 1
        try
            obj = parse_strict_json(bad_raw)
            verify_certificate(obj)
        catch err
            if err isa CertRejectError
                passed += 1
                println("  [PASS-REJECT] ", name, ": ", err.msg)
                return
            end
            rethrow(err)
        end
        error("NEGATIVE CONTROL FAILED TO REJECT: " * name)
    end

    function expect_reject_obj(name::String, bad_obj, must_contain::String = "")
        total += 1
        try
            verify_certificate(bad_obj)
        catch err
            if err isa CertRejectError
                if !isempty(must_contain) && !occursin(must_contain, err.msg)
                    error("NEGATIVE CONTROL " * name * " rejected for unexpected reason: " * err.msg)
                end
                passed += 1
                println("  [PASS-REJECT] ", name, ": ", err.msg)
                return
            end
            rethrow(err)
        end
        error("NEGATIVE CONTROL FAILED TO REJECT: " * name)
    end

    expect_reject_str("NC1_dup_key_root", "{\"constant_id\":\"C_22a\",\"constant_id\":\"C_22a\"}")
    expect_reject_str("NC2_dup_key_nested", "{\"parameters\":{\"d\":1000000000,\"d\":1000000000}}")
    expect_reject_str("NC3_json_float", "{\"claimed_upper_bound\":8.568889}")
    expect_reject_str("NC4_json_sci_float", "{\"parameters\":{\"d\":1E9}}")
    expect_reject_str("NC5_json_nan", "{\"parameters\":{\"d\":NaN}}")

    c6 = deepcopy(cert); c6["g_int"][1] = BigInt(1) << 63
    expect_reject_obj("NC6_int64_overflow", c6)

    c7 = deepcopy(cert); c7["claimed_upper_bound"] = "8568888/1000000"
    expect_reject_obj("NC7_forged_ub", c7)

    c8 = deepcopy(cert); c8["g_int"] = Any[-v for v in c8["g_int"]]
    expect_reject_obj("NC8_broken_G_pos", c8)

    c9 = deepcopy(cert); c9["y_int"][1][1] = c9["y_int"][1][1] + BigInt(500000000)
    expect_reject_obj("NC9_broken_E_pos", c9)

    c10 = deepcopy(cert); c10["q_int"][1] = BigInt(100000000000)
    expect_reject_obj("NC10_broken_lam_pos", c10)

    c11 = deepcopy(cert); c11["parameters"]["Nu_fejer"] = BigInt(854)
    expect_reject_obj("NC11_insufficient_Nu", c11, "insufficient")

    c12 = deepcopy(cert)
    c12["P_int"] = Any[Any[BigInt(0) for _ in r] for r in c12["P_int"]]
    expect_reject_obj("NC12_zero_P_int", c12)

    c13 = deepcopy(cert); c13["parameters"]["Nu_fejer"] = BigInt(857)
    expect_reject_obj("NC13_odd_Nu", c13, "even")

    return passed, total
end

function main()
    run_nc = !("--no-nc" in ARGS)
    pos_args = [a for a in ARGS if a != "--no-nc"]
    cert_path = length(pos_args) >= 1 ? pos_args[1] : joinpath(@__DIR__, "c22a_ub_cert.json")
    raw = read(cert_path, String)
    cert = parse_strict_json(raw)
    res = verify_certificate(cert)
    println("C_22a UB ENGINE-2 PASS: claimed=", res["claimed_upper_bound"],
            " certified_ub_10dp=", res["certified_ratio_ub_10dp"],
            " leaves=", res["leaves"], " degrees=", res["degrees"],
            " bern_ms=", res["bern_ms"], " total_ms=", res["total_ms"])
    if run_nc
        p, t = run_negative_controls(cert)
        println("C_22a UB ENGINE-2 NCs REJECTED: ", p, "/", t)
    end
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
