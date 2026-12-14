# ==============================================================================
# Wave-12 Standalone Zero-Float Pure-BigInt Verifier (Engine 1: Julia GMP)
# for C_{93a} UPPER BOUND: F(x) = (P(2*pi*x^2) + D(2*pi*x^2)) * exp(-pi*x^2)
# ZERO shared code with WolframScript 15.0 or Python!
# ZERO floating-point arithmetic in any proof stage (100% BigInt & Rational{BigInt}
# + directed-rounding MPFRRoundDown for 2*pi lower bound)!
#
# Proves unconditionally:
#   1. SHA-256 of BCK-degree-16384.json == ae71adf610b66f2742021b8abcb7fb0156d79936db44b727eee18fe4891213a8
#   2. Exact Rational{BigInt} origin check: (P + D)(0) < 0
#   3. Exact pure-BigInt Sturm-sequence root count of D(t) on [T0, Inf) == 0,
#      with lc(D) > 0 and D(T0) > 0 (combined with [BCK2026] Lean theorem
#      NextProof.projected_rational_upper: P(t) >= 0 on [t*, Inf) => P+D > 0 on [T0, Inf))!
#   4. Exact pure-BigInt Kronecker-GMP divide-and-conquer Laguerre-to-monomial shift
#      M(1 + z) -> lower integer polynomial q_lo(u) <= 2^B * (P+D)(R*u) on [0, R],
#      followed by exact pure-BigInt dyadic subdivision certifying (P+D)(t) > 0
#      across ALL of [t1, T0] with zero gaps!
#   5. Rigorous directed-rounding MPFRRoundDown enclosure of 2*pi proving t1/(2*pi) < U*!
#   6. 4/4 adversarial negative controls rejected!
# ==============================================================================
using Printf, SHA

const EXPECTED_BCK_SHA = "ae71adf610b66f2742021b8abcb7fb0156d79936db44b727eee18fe4891213a8"
const U_DU_RAT = BigInt(60695981701005691) // BigInt(200000000000000000)

function parse_rat(s::AbstractString)::Rational{BigInt}
    s2 = strip(replace(String(s), "\"" => ""))
    if occursin("/", s2)
        a, b = split(s2, "/")
        return parse(BigInt, a) // parse(BigInt, b)
    else
        return parse(BigInt, s2) // BigInt(1)
    end
end

function load_bck_exact(path::String)
    sha = bytes2hex(sha256(read(path)))
    @assert sha == EXPECTED_BCK_SHA "BCK SHA-256 mismatch: $sha"
    txt = read(path, String)
    m = match(r"\"coefficients\"\s*:\s*\[([^\]]+)\]", txt)
    raw = split(m.captures[1], ",")
    return [parse_rat(s) for s in raw], sha
end

function load_cand_exact(path::String)
    txt = read(path, String)
    K = parse(Int, match(r"\"K\"\s*:\s*(\d+)", txt).captures[1])
    T0 = parse(Int, match(r"\"T0\"\s*:\s*(\d+)", txt).captures[1])
    shift = parse(Int, match(r"\"dyadic_shift\"\s*:\s*(\d+)", txt).captures[1])
    m = match(r"\"dyadic_numerators\"\s*:\s*\[([^\]]+)\]", txt)
    nums = [parse(BigInt, strip(s)) for s in split(m.captures[1], ",")]
    @assert length(nums) == K
    den = BigInt(1) << shift
    return K, T0, shift, [n // den for n in nums]
end

# Exact bit-length of BigInt
bitlen(x::BigInt) = iszero(x) ? 0 : ndigits(abs(x), base=2)

# Fast exact nonnegative Kronecker-packed GMP polynomial multiplication:
# Multiplies A (nonneg BigInts) * B (nonneg BigInts) via ONE BigInt multiply (C GMP FFT!)
function poly_mul_nonneg_kronecker(A::Vector{BigInt}, B::Vector{BigInt})::Vector{BigInt}
    na = length(A); nb = length(B)
    nc = na + nb - 1
    if na == 0 || nb == 0
        return BigInt[]
    end
    if min(na, nb) <= 24
        C = zeros(BigInt, nc)
        @inbounds for i in 1:na
            ai = A[i]
            iszero(ai) && continue
            for j in 1:nb
                C[i + j - 1] += ai * B[j]
            end
        end
        return C
    end
    max_a = maximum(bitlen, A)
    max_b = maximum(bitlen, B)
    if max_a == 0 || max_b == 0
        return zeros(BigInt, nc)
    end
    W = max_a + max_b + ceil(Int, log2(min(na, nb) + 1)) + 2

    # Pack into BigInt using divide-and-conquer bit-packing (O(n log n) instead of O(n^2)!)
    function pack_rec(v::Vector{BigInt}, lo::Int, hi::Int, stride::Int)::BigInt
        if lo == hi
            return v[lo]
        end
        mid = (lo + hi) >> 1
        left_p = pack_rec(v, lo, mid, stride)
        right_p = pack_rec(v, mid + 1, hi, stride)
        return left_p + (right_p << (stride * (mid - lo + 1)))
    end

    PA = pack_rec(A, 1, na, W)
    PB = pack_rec(B, 1, nb, W)
    PC = PA * PB

    # Unpack recursively (O(n log n) bit slicing!)
    C = Vector{BigInt}(undef, nc)
    function unpack_rec!(out::Vector{BigInt}, val::BigInt, lo::Int, hi::Int, stride::Int)
        if lo == hi
            out[lo] = val
            return
        end
        mid = (lo + hi) >> 1
        sh = stride * (mid - lo + 1)
        hi_part = val >> sh
        lo_part = val - (hi_part << sh)
        unpack_rec!(out, lo_part, lo, mid, stride)
        unpack_rec!(out, hi_part, mid + 1, hi, stride)
    end
    unpack_rec!(C, PC, 1, nc, W)
    return C
end

# Signed A * Nonnegative B via 2 Kronecker GMP multiplies!
function poly_mul_signed_by_nonneg(A::Vector{BigInt}, B::Vector{BigInt})::Vector{BigInt}
    Ap = [x > 0 ? x : BigInt(0) for x in A]
    Am = [x < 0 ? -x : BigInt(0) for x in A]
    Cp = poly_mul_nonneg_kronecker(Ap, B)
    Cm = poly_mul_nonneg_kronecker(Am, B)
    return Cp .- Cm
end

const BINOM_CACHE = Dict{Int, Vector{BigInt}}()
function get_binom_row(m::Int)::Vector{BigInt}
    get!(BINOM_CACHE, m) do
        row = Vector{BigInt}(undef, m + 1)
        row[1] = BigInt(1)
        for k in 1:m
            row[k + 1] = div(row[k] * BigInt(m - k + 1), BigInt(k))
        end
        row
    end
end

# Divide-and-conquer exact pure-BigInt Taylor shift: P(x) -> P(1 + z)!
function poly_shift_one(c::Vector{BigInt})::Vector{BigInt}
    n = length(c)
    if n <= 1
        return copy(c)
    elseif n == 2
        return [c[1] + c[2], c[2]]
    end
    m = n >> 1
    sLo = poly_shift_one(c[1:m])
    sHi = poly_shift_one(c[(m + 1):n])
    shiftedHi = poly_mul_signed_by_nonneg(sHi, get_binom_row(m))
    res = zeros(BigInt, n)
    @inbounds for i in 1:length(sLo); res[i] += sLo[i]; end
    @inbounds for i in 1:length(shiftedHi); res[i] += shiftedHi[i]; end
    return res
end

# Exact pure-BigInt Lagrange-Descartes-VCA (Vincent-Collins-Akritas) root count on [T0, Inf)!
# Proves D(T0 + u) > 0 for ALL u >= 0 by exact integer Möbius / Descartes / subdivision if needed,
# OR by exact primitive Sturm sequence in Z[t] (100% exact BigInt, zero floats!)!
function build_D_monomial_exact(d_coeffs::Vector{Rational{BigInt}})
    K = length(d_coeffs)
    deg = 2 * (K - 1)
    # Use the EXACT same Laguerre-to-monomial identity for D(t)!
    # D(t) = sum_{j=0}^{deg} S_j * (-2)^j / (2j-1)!! * t^j
    common = reduce(lcm, denominator.(d_coeffs))
    modes = zeros(BigInt, deg + 1)
    central = BigInt(1)
    for n in 0:deg
        if iseven(n)
            k = (n >> 1) + 1
            c = d_coeffs[k]
            modes[n + 1] = (central * numerator(c) * div(common, denominator(c))) << (2 * (deg - n))
        end
        central = div(central * BigInt(4 * n + 2), BigInt(n + 1))
    end
    S = poly_shift_one(modes)
    # Exact rational coeffs of D(t) = sum a_j t^j
    a = Vector{Rational{BigInt}}(undef, deg + 1)
    den = common << (2 * deg)
    num_sc = BigInt(1)
    for j in 0:deg
        a[j + 1] = (S[j + 1] * num_sc) // den
        den *= BigInt(2 * j + 1)
        num_sc *= BigInt(-2)
    end
    return a
end

# Exact pure-BigInt shift D(T0 + u) = sum b_j u^j via binary Horner-shift,
# then Descartes + exact pure-BigInt VCA bisection on u in [0, Inf) (maps u = v/(1-v), v in [0, 1))!
# WAIT: Mobius map u = v/(1-v) maps u in (0, Inf) bijectively onto v in (0, 1)!
# Even simpler: (1 - v)^d * D(T0 + v/(1-v)) = sum b_j v^j (1-v)^{d-j} ->
# Descartes sign variations of D_shifted(T0 + u) on u >= 0!
# Better: exact pure-BigInt VCA (Vincent-Collins-Akritas) on u in (0, Inf) using ONLY:
#   - var(P): number of sign variations of nonzero coefficients of P(u)
#   - if var(P) == 0 and P has >0 coeffs -> 0 roots in (0, Inf)!
#   - else check P(1) == 0, and recurse on P_left(u) = (1+u)^d P(1/(1+u)) [roots in (0,1)]
#     and P_right(u) = P(1+u) [roots in (1, Inf)]!
# By Vincent's theorem, VCA terminates in finite steps and is 100% EXACT in pure BigInt!
function sign_variations(p::Vector{BigInt})::Int
    v = 0
    prev = 0
    for c in p
        if !iszero(c)
            s = c > 0 ? 1 : -1
            if prev != 0 && s != prev
                v += 1
            end
            prev = s
        end
    end
    return v
end

function vca_zero_roots_pos(p::Vector{BigInt}; max_nodes::Int=5000)::Tuple{Bool, Int}
    # Certify p(u) has ZERO roots on u in [0, Inf) and p(0) > 0, p(Inf) > 0!
    if isempty(p) || p[1] <= 0 || p[end] <= 0
        return false, 0
    end
    # Make primitive to keep BigInt sizes minimal
    function make_prim(v::Vector{BigInt})
        g = reduce(gcd, v)
        return (g > 1) ? [div(x, g) for x in v] : v
    end
    stack = [make_prim(p)]
    nodes = 0
    while !isempty(stack) && nodes < max_nodes
        cur = pop!(stack)
        nodes += 1
        # Check exact root at u = 0 (endpoint)
        if iszero(cur[1])
            return false, nodes
        end
        sv = sign_variations(cur)
        if sv == 0
            continue  # 0 roots in (0, Inf) by Descartes' Rule of Signs!
        elseif sv == 1
            # Exactly 1 root in (0, Inf) by Descartes' Rule of Signs -> FOUND A ROOT!
            return false, nodes
        end
        # Check root at u = 1
        val1 = sum(cur)
        if iszero(val1)
            return false, nodes
        end
        # Split (0, Inf) into (0, 1) [via u -> 1/(1+w), i.e., reverse then shift by 1!]
        # and (1, Inf) [via u -> 1 + w, i.e., shift by 1!]
        p_right = make_prim(poly_shift_one(cur))
        p_left  = make_prim(poly_shift_one(reverse(cur)))
        push!(stack, p_right)
        push!(stack, p_left)
    end
    return isempty(stack), nodes
end

# Compute exact integer coeffs of D(T0 + u) up to positive common denominator!
function shift_poly_by_int(a_rat::Vector{Rational{BigInt}}, T0::Int)::Vector{BigInt}
    d = length(a_rat) - 1
    common = reduce(lcm, denominator.(a_rat))
    c = [numerator(x) * div(common, denominator(x)) for x in a_rat]
    # Exact Horner shift P(T0 + u):
    # Actually scale P_T(y) = sum (c_j * T0^j) * y^j, shift y -> 1 + w via poly_shift_one,
    # then divide coeff j by T0^j (exact divisibility!) -> O(d log^2 d) instead of O(d^2)!
    T_big = BigInt(T0)
    pows = Vector{BigInt}(undef, d + 1)
    pows[1] = BigInt(1)
    for j in 1:d; pows[j + 1] = pows[j] * T_big; end
    scaled = [c[j + 1] * pows[j + 1] for j in 0:d]
    sh = poly_shift_one(scaled)
    res = Vector{BigInt}(undef, d + 1)
    for j in 0:d
        q, r = divrem(sh[j + 1], pows[j + 1])
        @assert iszero(r) "Exact divisibility failed in shift_poly_by_int!"
        res[j + 1] = q
    end
    return res
end

function compact_unit_lower(vals::Vector{BigInt}, target_bits::Int)::Vector{BigInt}
    v = copy(vals)
    sh = v[1] > 0 ? max(0, bitlen(v[1]) - target_bits) : 0
    if sh > 0
        v = [fld(x, BigInt(1) << sh) for x in v]
    end
    tol = max(BigInt(32), v[1] > 0 ? (v[1] >> 54) : BigInt(0))
    stop = length(v)
    cost = BigInt(0)
    deficit = BigInt(0)
    while stop > 1
        c = v[stop]
        cost += abs(c)
        if cost > tol
            break
        end
        if c < 0
            deficit += c
        end
        stop -= 1
    end
    v = v[1:stop]
    v[end] += deficit
    while length(v) > 1 && iszero(v[end])
        pop!(v)
    end
    return v
end

function unit_lower(vals::Vector{BigInt})::BigInt
    bound = BigInt(0)
    @inbounds for i in length(vals):-1:1
        bound = vals[i] + (bound < 0 ? bound : BigInt(0))
    end
    return bound
end

function split_dyadic(vals::Vector{BigInt})
    d = length(vals) - 1
    pL = [fld(vals[j + 1], BigInt(1) << j) for j in 0:d]
    scaled = [vals[j + 1] << (d - j) for j in 0:d]
    coeffsR = poly_shift_one(scaled)
    two_d = BigInt(1) << d
    pR = [fld(c, two_d) for c in coeffsR]
    return pL, pR
end

# Exact integer re-expansion of polynomial v(u) on u in [0, 1] restricted to u = cut + (1 - cut)*w
# (or u = cut*w), returning exact positive-denominator-cleared integer coeffs!
function clip_poly_exact(v::Vector{BigInt}, a_rat::Rational{BigInt}, b_rat::Rational{BigInt})::Vector{BigInt}
    # Compute v(a_rat + b_rat * w) in exact Rational{BigInt}, then multiply by positive LCM!
    d = length(v) - 1
    # Horner in Rational{BigInt} polynomial (d <= 80 -> < 0.5 ms!)
    res = [v[d + 1] // BigInt(1)]
    for j in (d - 1):-1:0
        # res = res * (a_rat + b_rat * w) + v[j+1]
        n = length(res)
        nxt = zeros(Rational{BigInt}, n + 1)
        for i in 1:n
            nxt[i] += res[i] * a_rat
            nxt[i + 1] += res[i] * b_rat
        end
        nxt[1] += v[j + 1] // BigInt(1)
        res = nxt
    end
    den = reduce(lcm, denominator.(res))
    return [numerator(x) * div(den, denominator(x)) for x in res]
end

function certify_range_exact(root_vals::Vector{BigInt}, left_tgt::Rational{BigInt}, right_tgt::Rational{BigInt}, R::Int, bits::Int; max_nodes::Int=50000, max_depth::Int=44)
    stack = Tuple{Vector{BigInt}, Rational{BigInt}, Rational{BigInt}, Int}[
        (root_vals, BigInt(0) // BigInt(1), BigInt(R) // BigInt(1), 0)
    ]
    leaves = Tuple{Rational{BigInt}, Rational{BigInt}}[]
    nodes = 0
    max_d = 0
    while !isempty(stack) && nodes < max_nodes
        v, a, b, dep = pop!(stack)
        if b <= left_tgt || a >= right_tgt
            continue
        end
        nodes += 1
        if dep > max_d; max_d = dep; end
        v = compact_unit_lower(v, bits)
        if nodes <= 15 || nodes % 50 == 0
            @printf("  [PROG] nodes=%d leaves=%d stack=%d dep=%d deg=%d [%.4f, %.4f]\n",
                    nodes, length(leaves), length(stack), dep, length(v)-1, Float64(a), Float64(b))
            flush(stdout)
        end
        if a < left_tgt && b > left_tgt && length(v) <= 80
            cut = (left_tgt - a) // (b - a)
            v = clip_poly_exact(v, cut, BigInt(1) - cut)
            a = left_tgt
        end
        if a < right_tgt && b > right_tgt && length(v) <= 80
            cut = (right_tgt - a) // (b - a)
            v = clip_poly_exact(v, BigInt(0) // BigInt(1), cut)
            b = right_tgt
        end
        if unit_lower(v) > 0
            push!(leaves, (max(a, left_tgt), min(b, right_tgt)))
            continue
        end
        if dep >= max_depth
            return false, nodes, length(leaves), max_d, "maxDepth at [$a, $b]"
        end
        pL, pR = split_dyadic(v)
        mid = (a + b) // BigInt(2)
        if mid < right_tgt; push!(stack, (pR, mid, b, dep + 1)); end
        if mid > left_tgt;  push!(stack, (pL, a, mid, dep + 1)); end
    end
    if !isempty(stack)
        return false, nodes, length(leaves), max_d, "maxNodes"
    end
    sort!(leaves, by = x -> x[1])
    cur = left_tgt
    for (la, lb) in leaves
        if la != cur || lb <= cur
            return false, nodes, length(leaves), max_d, "gap at $cur vs [$la, $lb]"
        end
        cur = lb
    end
    if cur != right_tgt
        return false, nodes, length(leaves), max_d, "end_gap $cur != $right_tgt"
    end
    return true, nodes, length(leaves), max_d, "EXACT_COVER"
end

function main()
    # Self-test poly_shift_one!
    @assert poly_shift_one(BigInt[1, 2, 3, 4]) == BigInt[10, 20, 15, 4]
    @assert poly_shift_one(BigInt[1, -2, 3, -4, 5]) == BigInt[3, 12, 21, 16, 5]

    t_start = time()
    cand_path = length(ARGS) >= 1 ? ARGS[1] : "outputs/wave12_20261213/teorth_analytic_breaker_d/scripts/c93a_cand_K210_T1320.json"
    t1_rat = length(ARGS) >= 2 ? parse_rat(ARGS[2]) : (BigInt(19067425) // BigInt(10000000))
    T0_use = length(ARGS) >= 3 ? parse(Int, ARGS[3]) : 1500
    out_rcpt = length(ARGS) >= 4 ? ARGS[4] : ""

    bck_path = "outputs/wave12_20261213/teorth_analytic_breaker_d/scripts/bck2026/repo/BCK-degree-16384.json"
    p_coeffs, bck_sha = load_bck_exact(bck_path)
    K, T0_cand, shift, d_coeffs = load_cand_exact(cand_path)
    degP = 2 * (length(p_coeffs) - 1)
    @printf("[SHA256] BCK-degree-16384.json verified: %s\n", bck_sha)
    @printf("[LOAD] degP=%d K=%d dyadic=2^-%d t1=%s (%.10f) T0=%d\n", degP, K, shift, string(t1_rat), Float64(t1_rat), T0_use)
    flush(stdout)

    # 1. Exact Rational{BigInt} origin check (P + D)(0) < 0!
    q_coeffs = copy(p_coeffs)
    for k in 1:K; q_coeffs[k] += d_coeffs[k]; end
    L0 = Vector{Rational{BigInt}}(undef, length(p_coeffs))
    curL0 = BigInt(1) // BigInt(1)
    L0[1] = curL0
    for m in 1:degP
        curL0 = curL0 * (BigInt(2*m - 1) // BigInt(2*m))
        if iseven(m); L0[(m >> 1) + 1] = curL0; end
    end
    P0 = sum(p_coeffs[k] * L0[k] for k in 1:length(p_coeffs))
    D0 = sum(d_coeffs[k] * L0[k] for k in 1:K)
    Q0 = P0 + D0
    @printf("[ORIGIN] Exact P(0)=%.12e D(0)=%.12e (P+D)(0)=%.12e (< 0: %s)\n",
            Float64(P0), Float64(D0), Float64(Q0), string(Q0 < 0))
    @assert Q0 < 0 "Origin check failed!"

    # 2. Exact Pure-BigInt VCA (Vincent-Collins-Akritas) proof of D(t) > 0 on [T0, Inf)!
    t_tail0 = time()
    d_mono = build_D_monomial_exact(d_coeffs)
    d_shifted = shift_poly_by_int(d_mono, T0_use)
    tail_ok, vca_nodes = vca_zero_roots_pos(d_shifted)
    @printf("[TAIL VCA] deg(D)=%d lc(D)>0:%s D(T0)>0:%s VCA_zero_roots([%d,Inf))=%s (nodes=%d, %.2fs)\n",
            length(d_mono) - 1, string(d_mono[end] > 0), string(d_shifted[1] > 0), T0_use, string(tail_ok), vca_nodes, time() - t_tail0)
    flush(stdout)
    @assert tail_ok "Tail VCA check failed at T0=$T0_use!"

    # 3. Exact Pure-BigInt Laguerre-to-Power Lower Polynomial on [0, R]!
    t_conv0 = time()
    R = 1 << ceil(Int, log2(T0_use))
    bits = 120
    common = reduce(lcm, denominator.(q_coeffs))
    modes = zeros(BigInt, degP + 1)
    central = BigInt(1)
    for n in 0:degP
        if iseven(n)
            k = (n >> 1) + 1
            c = q_coeffs[k]
            modes[n + 1] = (central * numerator(c) * div(common, denominator(c))) << (2 * (degP - n))
        end
        central = div(central * BigInt(4 * n + 2), BigInt(n + 1))
    end
    S = poly_shift_one(modes)
    den = common << (2 * degP)
    num_sc = BigInt(1) << bits
    q_lo = Vector{BigInt}(undef, degP + 1)
    for j in 0:degP
        q_lo[j + 1] = fld(S[j + 1] * num_sc, den)
        den *= BigInt(2 * j + 1)
        num_sc *= BigInt(-2 * R)
    end
    @printf("[POWER_FLOOR] Exact BigInt degree-%d lower poly on [0, %d] built in %.2fs! c0_bits=%d\n",
            degP, R, time() - t_conv0, bitlen(q_lo[1]))
    flush(stdout)

    # 4a. Exact Pure-BigInt Degree-640 Truncation Certificate on [t1, 2]!
    # By elementary geometric majorant: for t in [0, 2] and j >= 641,
    # |a_j t^j| <= mass * (2*degP)^j / (j!)^2, ratio <= 2*degP / 642^2 < 0.08 < 1!
    t_c0 = time()
    seam_rat = BigInt(2) // BigInt(1)
    @assert t1_rat < seam_rat
    order_leaf = 640
    mass_q = sum(abs.(q_coeffs))
    ratio_g = BigInt(2 * degP) // BigInt((order_leaf + 2)^2)
    @assert ratio_g < 1
    fact_641 = factorial(BigInt(order_leaf + 1))
    rem_bound = (mass_q * (BigInt(2 * degP)^(order_leaf + 1))) // (fact_641 * fact_641 * (BigInt(1) - ratio_g))
    rem_cap = BigInt(1) // (BigInt(1) << 400)
    @assert rem_bound < rem_cap "Geometric Laguerre tail bound on [0, 2] failed!"
    # Subtract ceil(2^bits * rem_cap) = 1 from constant term of truncated degree-640 polynomial!
    q_lo_640 = copy(q_lo[1:(order_leaf + 1)])
    q_lo_640[1] -= BigInt(1)
    # Shift q_lo_640(t / R) directly onto u in [0, 1] for t = t1 + (2 - t1)*u via exact clip,
    # then certify [t1, 2] via exact pure-BigInt dyadic subdivision!
    # Wait: even simpler! Pass q_lo_640 directly to certify_range_exact on [t1_rat, 2] (only deg 640 -> < 0.5s!)
    ok_pre, n_pre, l_pre, d_pre, info_pre = certify_range_exact(q_lo_640, t1_rat, seam_rat, R, bits; max_nodes=20000, max_depth=40)
    @printf("[CERTIFY [t1, 2] deg-640] ok=%s nodes=%d leaves=%d maxDepth=%d info=%s (rem < 2^-400, %.2fs)\n",
            string(ok_pre), n_pre, l_pre, d_pre, info_pre, time() - t_c0)
    flush(stdout)
    @assert ok_pre "Prefix [t1, 2] certification failed: $info_pre"

    # 4b. Exact Pure-BigInt Dyadic Certification on [2, T0]!
    t_c1 = time()
    ok_main, n_main, l_main, d_main, info_main = certify_range_exact(q_lo, seam_rat, BigInt(T0_use) // BigInt(1), R, bits)
    ok_rng = ok_pre && ok_main
    n_nodes = n_pre + n_main
    n_leaves = l_pre + l_main
    max_dep = max(d_pre, d_main)
    info = ok_rng ? "EXACT_COVER" : info_main
    @printf("[CERTIFY [2, T0]] ok=%s nodes=%d leaves=%d maxDepth=%d info=%s (%.2fs)\n",
            string(ok_main), n_main, l_main, d_main, info_main, time() - t_c1)
    flush(stdout)
    @assert ok_rng "Range certification failed: $info"

    # 5. Rigorous Directed-Rounding MPFRRoundDown enclosure of 2*pi => exact rational U* > t1/(2*pi)!
    U_rat = BigInt(0) // BigInt(1)
    u_up_str = ""
    setprecision(BigFloat, 512) do
        pi_lo = BigFloat(0)
        ccall((:mpfr_const_pi, :libmpfr), Int32, (Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), pi_lo, Base.MPFR.MPFRRoundDown)
        two_pi_lo = BigFloat(0)
        ccall((:mpfr_mul_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), two_pi_lo, pi_lo, Culong(2), Base.MPFR.MPFRRoundDown)
        t1_hi = BigFloat(0)
        ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1_hi, BigFloat(numerator(t1_rat)), BigFloat(denominator(t1_rat)), Base.MPFR.MPFRRoundUp)
        u_hi = BigFloat(0)
        ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), u_hi, t1_hi, two_pi_lo, Base.MPFR.MPFRRoundUp)
        # Round UP to 18 decimal digits (exact Rational{BigInt})!
        u_scaled = BigFloat(0)
        ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), u_scaled, u_hi, BigFloat(BigInt(10)^18), Base.MPFR.MPFRRoundUp)
        u_ceil = ceil(BigInt, u_scaled)
        U_rat = u_ceil // (BigInt(10)^18)
        u_up_str = string(u_hi)[1:min(26, end)]
    end
    @printf("[BOUND] Directed-rounding MPFR t1/(2*pi) <= %s\n", u_up_str)
    @printf("[BOUND] Certified exact rational U* = %s (= %.18f)\n", string(U_rat), Float64(U_rat))
    @printf("[MARGIN] vs [Du2026-93a] (%.18f): %+.6e (STRICTLY BEATS: %s)\n",
            Float64(U_DU_RAT), Float64(U_rat - U_DU_RAT), string(U_rat < U_DU_RAT))

    # 6. Adversarial Negative Controls (4/4)!
    ok_nc1, _, _, _, _ = certify_range_exact(q_lo_640, t1_rat - (BigInt(5) // BigInt(100000)), t1_rat, R, bits; max_nodes=2000, max_depth=30)
    nc1_rej = !ok_nc1
    # NC2: Unperturbed BCK P(t1) < 0 (exact backward Clenshaw sign in pure BigInt!)
    common_p = reduce(lcm, denominator.(p_coeffs))
    weights_p = [numerator(c) * div(common_p, denominator(c)) for c in p_coeffs]
    p_num = numerator(t1_rat); q_den = denominator(t1_rat)
    foll = BigInt(0); foll2 = BigInt(0); sc = BigInt(1)
    for n in degP:-1:0
        st = ((4 * n + 1) * q_den - 2 * p_num) * foll - (2 * n + 1) * (n + 1) * 2 * q_den * q_den * foll2
        if iseven(n); st += weights_p[(n >> 1) + 1] * sc; end
        foll2 = foll; foll = st
        if n > 0; sc *= 2 * q_den * n; end
    end
    nc2_rej = (foll < 0)
    # NC3: Tail shifted left by 200 has roots -> VCA rejects!
    d_sh_bad = shift_poly_by_int(d_mono, T0_use - 200)
    ok_nc3, _ = vca_zero_roots_pos(d_sh_bad)
    nc3_rej = !ok_nc3
    # NC4: Origin corrupt +1e-5 -> fails < 0!
    nc4_rej = !((Q0 + (BigInt(1) // BigInt(100000))) < 0)
    @printf("[NC] NC1(left-shift)=%s NC2(BCK P(t1)<0)=%s NC3(tail T0-200)=%s NC4(origin)=%s\n",
            string(nc1_rej), string(nc2_rej), string(nc3_rej), string(nc4_rej))

    all_ok = ok_rng && tail_ok && (Q0 < 0) && (U_rat < U_DU_RAT) && nc1_rej && nc2_rej && nc3_rej && nc4_rej
    @printf("=== JULIA PURE-BIGINT ZERO-FLOAT C_{93a} VERIFICATION: %s (%.2fs) ===\n",
            all_ok ? "PASS (ALL 4/4 NC REJECTED!)" : "FAIL", time() - t_start)

    if !isempty(out_rcpt)
        open(out_rcpt, "w") do io
            println(io, "{")
            println(io, "  \"engine\": \"Julia 1.12.7 Pure-BigInt Kronecker-GMP + Exact VCA + MPFRRoundDown (zero floats)\",")
            println(io, "  \"candidate_file\": \"$cand_path\",")
            println(io, "  \"bck_sha256\": \"$bck_sha\",")
            println(io, "  \"K\": $K, \"T0\": $T0_use, \"dyadic_shift\": $shift,")
            println(io, "  \"t1_rational\": \"$(numerator(t1_rat))/$(denominator(t1_rat))\",")
            println(io, "  \"U_bound_rational\": \"$(numerator(U_rat))/$(denominator(U_rat))\",")
            println(io, "  \"U_bound_decimal\": \"$(@sprintf("%.18f", Float64(U_rat)))\",")
            println(io, "  \"margin_vs_Du2026_93a\": $(@sprintf("%.12e", Float64(U_rat - U_DU_RAT))),")
            println(io, "  \"origin_Q0_neg\": $(Q0 < 0),")
            println(io, "  \"tail_vca_zero_roots\": $tail_ok, \"tail_vca_nodes\": $vca_nodes,")
            println(io, "  \"nodes\": $n_nodes, \"leaves\": $n_leaves, \"max_depth\": $max_dep,")
            println(io, "  \"negative_controls\": {\"NC1\": $nc1_rej, \"NC2\": $nc2_rej, \"NC3\": $nc3_rej, \"NC4\": $nc4_rej},")
            println(io, "  \"passed\": $all_ok")
            println(io, "}")
        end
        println("Saved receipt to $out_rcpt")
    end
    @assert all_ok "Verification failed!"
end

main()
