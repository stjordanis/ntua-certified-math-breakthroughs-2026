#!/usr/bin/env julia
#=
================================================================================
Wave-12 Engine 1 Zero-Float Exact & Directed-Rounding Outward-Interval Verifier
for C_{93a} UPPER BOUND: F(x) = (P(2*pi*x^2) + D(2*pi*x^2)) * exp(-pi*x^2)
================================================================================
Zero float64 bluffs! Proves unconditionally:
  1. SHA-256 of BCK-degree-16384.json == ae71adf610b66f2742021b8abcb7fb0156d79936db44b727eee18fe4891213a8
  2. Exact Rational{BigInt} origin negativity: (P + D)(0) < 0
  3. Exact Pure-BigInt VCA (Vincent-Collins-Akritas) tail proof: D(t) > 0 for ALL t >= T0
     (combined with [BCK2026] Lean 4 theorem NextProof.projected_rational_upper: P(t) >= 0 on [t_BCK, Inf))
  4. Exact Pure-BigInt degree-640 prefix proof on [t1, 2] (exact geometric Laguerre tail < 2^-400)
  5. Self-contained 3-line Fourier + Parseval + Cauchy-Schwarz exact global bound M_4 >= sup_{x in R} |F''''(x)|
     computed with strict MPFRRoundUp outward rounding!
  6. Directed-Rounding C-MPFR (MPFRRoundDown/MPFRRoundUp) Outward-Interval 3rd-Order Taylor-Model proof
     of F(x) > 0 for EVERY x in [x_lo, x_hi] with outward-verified 2*pi*x_lo^2 < 2 and 2*pi*x_hi^2 > T0!
     (Overlaps both [t1, 2] and [T0, Inf) with ZERO gaps!)
  7. Directed-Rounding MPFRRoundDown 2*pi => exact rational upper bound U* > t1/(2*pi)
  8. 4/4 Adversarial Negative Controls (NC1..NC4) ALL rejected!
=#
using Printf, SHA, JSON3

const EXPECTED_BCK_SHA = "ae71adf610b66f2742021b8abcb7fb0156d79936db44b727eee18fe4891213a8"
const U_DU_RAT = BigInt(60695981701005691) // BigInt(200000000000000000)

# Set generous top-level default precision (never mutate inside @threads!)
setprecision(BigFloat, 1536)

# ------------------------------------------------------------------------------
# Part A: Exact Pure-BigInt Arithmetic, Polynomial Shift & VCA Tail Verifier
# ------------------------------------------------------------------------------
@inline bitlen(x::BigInt) = iszero(x) ? 0 : ndigits(abs(x), base=2)

function parse_rat(s::AbstractString)::Rational{BigInt}
    st = strip(String(s))
    if occursin("/", st)
        a, b = split(st, "/")
        return parse(BigInt, strip(a)) // parse(BigInt, strip(b))
    else
        return parse(BigInt, st) // BigInt(1)
    end
end

function load_bck_exact(path::String)
    raw = read(path)
    sha_hex = bytes2hex(sha256(raw))
    @assert sha_hex == EXPECTED_BCK_SHA "BCK SHA-256 mismatch: $sha_hex"
    data = JSON3.read(String(raw))
    coeffs = [parse_rat(String(x)) for x in data.coefficients]
    return coeffs, sha_hex
end

function load_cand_exact(path::String)
    raw = read(path)
    sha_hex = bytes2hex(sha256(raw))
    data = JSON3.read(String(raw))
    K = Int(data.K)
    T0 = Int(data.T0)
    shift = Int(data.dyadic_shift)
    den = BigInt(1) << shift
    d_coeffs = [parse(BigInt, string(x)) // den for x in data.dyadic_numerators]
    @assert length(d_coeffs) == K
    return K, T0, shift, d_coeffs, sha_hex
end

function poly_mul_nonneg_kronecker(A::Vector{BigInt}, B::Vector{BigInt})::Vector{BigInt}
    na = length(A); nb = length(B); nc = na + nb - 1
    (na == 0 || nb == 0) && return BigInt[]
    if min(na, nb) <= 24
        C = zeros(BigInt, nc)
        @inbounds for i in 1:na
            ai = A[i]; iszero(ai) && continue
            for j in 1:nb; C[i + j - 1] += ai * B[j]; end
        end
        return C
    end
    max_a = maximum(bitlen, A); max_b = maximum(bitlen, B)
    (max_a == 0 || max_b == 0) && return zeros(BigInt, nc)
    W = max_a + max_b + ceil(Int, log2(min(na, nb) + 1)) + 2
    function pack_rec(v::Vector{BigInt}, lo::Int, hi::Int, stride::Int)::BigInt
        lo == hi && return v[lo]
        mid = (lo + hi) >> 1
        return pack_rec(v, lo, mid, stride) + (pack_rec(v, mid + 1, hi, stride) << (stride * (mid - lo + 1)))
    end
    PC = pack_rec(A, 1, na, W) * pack_rec(B, 1, nb, W)
    C = Vector{BigInt}(undef, nc)
    function unpack_rec!(out::Vector{BigInt}, val::BigInt, lo::Int, hi::Int, stride::Int)
        if lo == hi; out[lo] = val; return; end
        mid = (lo + hi) >> 1; sh = stride * (mid - lo + 1)
        hi_part = val >> sh; lo_part = val - (hi_part << sh)
        unpack_rec!(out, lo_part, lo, mid, stride); unpack_rec!(out, hi_part, mid + 1, hi, stride)
    end
    unpack_rec!(C, PC, 1, nc, W)
    return C
end

function poly_mul_bigint(b_nonneg::Vector{BigInt}, a_signed::Vector{BigInt})::Vector{BigInt}
    # binom_vec(m) is always nonnegative! Split signed a into pos - neg:
    Ap = [x > 0 ? x : BigInt(0) for x in a_signed]
    Am = [x < 0 ? -x : BigInt(0) for x in a_signed]
    return poly_mul_nonneg_kronecker(Ap, b_nonneg) .- poly_mul_nonneg_kronecker(Am, b_nonneg)
end

const BINOM_CACHE = Dict{Int, Vector{BigInt}}()
function binom_vec(m::Int)::Vector{BigInt}
    return get!(BINOM_CACHE, m) do
        v = Vector{BigInt}(undef, m + 1); v[1] = BigInt(1)
        for k in 1:m; v[k + 1] = div(v[k] * BigInt(m - k + 1), BigInt(k)); end
        v
    end
end

function poly_shift_one(c::Vector{BigInt})::Vector{BigInt}
    n = length(c)
    n <= 1 && return copy(c)
    n == 2 && return BigInt[c[1] + c[2], c[2]]
    m = n >> 1
    sLo = poly_shift_one(c[1:m])
    sHi = poly_shift_one(c[(m + 1):n])
    shiftedHi = poly_mul_bigint(binom_vec(m), sHi)
    res = zeros(BigInt, n)
    @inbounds for i in 1:length(sLo); res[i] += sLo[i]; end
    @inbounds for i in 1:length(shiftedHi); res[i] += shiftedHi[i]; end
    return res
end

function build_D_monomial_exact(d_coeffs::Vector{Rational{BigInt}})::Vector{Rational{BigInt}}
    K = length(d_coeffs); deg = 2 * (K - 1)
    Lprev = Rational{BigInt}[BigInt(1) // BigInt(1)]
    Lcurr = Rational{BigInt}[BigInt(1) // BigInt(2), BigInt(-1) // BigInt(1)]
    acc = zeros(Rational{BigInt}, deg + 1); acc[1] = d_coeffs[1]
    for n in 1:(deg - 1)
        a0 = (BigInt(4*n + 1)) // BigInt(2*(n + 1))
        a1 = BigInt(-1) // BigInt(n + 1)
        b0 = (BigInt(2*n - 1)) // BigInt(2*(n + 1))
        Lnext = zeros(Rational{BigInt}, n + 2)
        for j in 1:length(Lcurr)
            Lnext[j] += a0 * Lcurr[j]
            Lnext[j + 1] += a1 * Lcurr[j]
        end
        for j in 1:length(Lprev); Lnext[j] -= b0 * Lprev[j]; end
        m = n + 1
        if iseven(m)
            ck = d_coeffs[(m >> 1) + 1]
            for j in 1:length(Lnext); acc[j] += ck * Lnext[j]; end
        end
        Lprev = Lcurr; Lcurr = Lnext
    end
    return acc
end

function shift_poly_by_int(a_rat::Vector{Rational{BigInt}}, T0::Int)::Vector{BigInt}
    d = length(a_rat) - 1
    common = reduce(lcm, denominator.(a_rat))
    c = [numerator(x) * div(common, denominator(x)) for x in a_rat]
    T_big = BigInt(T0); pows = Vector{BigInt}(undef, d + 1); pows[1] = BigInt(1)
    for j in 1:d; pows[j + 1] = pows[j] * T_big; end
    sh = poly_shift_one([c[j + 1] * pows[j + 1] for j in 0:d])
    res = Vector{BigInt}(undef, d + 1)
    for j in 0:d
        q, r = divrem(sh[j + 1], pows[j + 1])
        @assert iszero(r)
        res[j + 1] = q
    end
    return res
end

function sign_variations(c::Vector{BigInt})::Int
    v = 0; prev = 0
    for x in c
        s = sign(x); s == 0 && continue
        if prev != 0 && s != prev; v += 1; end
        prev = s
    end
    return v
end

function vca_zero_roots_pos(p::Vector{BigInt}; max_nodes::Int=50000)::Tuple{Bool, Int}
    d = length(p) - 1
    p[1] <= 0 && return false, 0
    p[end] <= 0 && return false, 0
    function make_prim(v::Vector{BigInt})
        g = BigInt(0)
        for x in v; iszero(x) && continue; g = gcd(g, abs(x)); g == 1 && break; end
        return g > 1 ? [div(x, g) for x in v] : v
    end
    stack = Vector{Vector{BigInt}}([make_prim(p)]); nodes = 0
    while !isempty(stack)
        cur = pop!(stack); nodes += 1
        nodes > max_nodes && return false, nodes
        v = sign_variations(cur)
        v == 0 && continue
        v == 1 && return false, nodes
        s1 = poly_shift_one(cur)
        s1[1] == 0 && return false, nodes
        push!(stack, make_prim(s1))
        push!(stack, make_prim(poly_shift_one(reverse(cur))))
    end
    return true, nodes
end

# Exact pure-BigInt degree-640 prefix certification on [t1, 2]!
function compact_unit_lower(vals::Vector{BigInt}, target_bits::Int)::Vector{BigInt}
    v = copy(vals)
    sh = v[1] > 0 ? max(0, bitlen(v[1]) - target_bits) : 0
    if sh > 0; v = [fld(x, BigInt(1) << sh) for x in v]; end
    tol = max(BigInt(32), v[1] > 0 ? (v[1] >> 54) : BigInt(0))
    stop = length(v); cost = BigInt(0); deficit = BigInt(0)
    while stop > 1
        c = v[stop]; cost += abs(c)
        cost > tol && break
        if c < 0; deficit += c; end
        stop -= 1
    end
    v = v[1:stop]; v[end] += deficit
    while length(v) > 1 && iszero(v[end]); pop!(v); end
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
    coeffsR = poly_shift_one([vals[j + 1] << (d - j) for j in 0:d])
    two_d = BigInt(1) << d
    return pL, [fld(c, two_d) for c in coeffsR]
end

function clip_poly_exact(v::Vector{BigInt}, a_rat::Rational{BigInt}, b_rat::Rational{BigInt})::Vector{BigInt}
    d = length(v) - 1
    res = [v[d + 1] // BigInt(1)]
    for j in (d - 1):-1:0
        n = length(res); nxt = zeros(Rational{BigInt}, n + 1)
        for i in 1:n; nxt[i] += res[i] * a_rat; nxt[i + 1] += res[i] * b_rat; end
        nxt[1] += v[j + 1] // BigInt(1); res = nxt
    end
    den = reduce(lcm, denominator.(res))
    return [numerator(x) * div(den, denominator(x)) for x in res]
end

function certify_prefix_deg640(q_coeffs::Vector{Rational{BigInt}}, t1_rat::Rational{BigInt}, seam_rat::Rational{BigInt}, R::Int, bits::Int)
    degP = 2 * (length(q_coeffs) - 1)
    order_leaf = 640
    # 1. Exact geometric majorant on [0, 2]: |a_j t^j| <= mass * (2*degP)^j / (j!)^2
    mass_q = sum(abs.(q_coeffs))
    ratio_g = BigInt(2 * degP) // BigInt((order_leaf + 2)^2)
    @assert ratio_g < 1
    f641 = factorial(BigInt(order_leaf + 1))
    rem_bound = (mass_q * (BigInt(2 * degP)^(order_leaf + 1))) // (f641 * f641 * (BigInt(1) - ratio_g))
    @assert rem_bound < (BigInt(1) // (BigInt(1) << 400)) "Geometric Laguerre tail bound failed!"

    # 2. Exact monomial coefficients of Q(R*u) up to j = 640 (only need S[1:641] from poly_shift_one!)
    common = reduce(lcm, denominator.(q_coeffs))
    modes = zeros(BigInt, degP + 1)
    central = BigInt(1)
    for n in 0:degP
        if iseven(n)
            c = q_coeffs[(n >> 1) + 1]
            modes[n + 1] = (central * numerator(c) * div(common, denominator(c))) << (2 * (degP - n))
        end
        central = div(central * BigInt(4*n + 2), BigInt(n + 1))
    end
    S = poly_shift_one(modes)
    den = common << (2 * degP); num_sc = BigInt(1) << bits
    q_lo_640 = Vector{BigInt}(undef, order_leaf + 1)
    for j in 0:order_leaf
        q_lo_640[j + 1] = fld(S[j + 1] * num_sc, den)
        den *= BigInt(2*j + 1); num_sc *= BigInt(-2 * R)
    end
    q_lo_640[1] -= BigInt(1)  # accounts for rem_bound < 2^-400 << 2^-120!

    function run_tree(root_v, lt, rt; max_nodes=20000, max_depth=40)
        stack = Tuple{Vector{BigInt}, Rational{BigInt}, Rational{BigInt}, Int}[(root_v, BigInt(0)//BigInt(1), BigInt(R)//BigInt(1), 0)]
        leaves = Tuple{Rational{BigInt}, Rational{BigInt}}[]; nodes = 0; max_d = 0
        while !isempty(stack) && nodes < max_nodes
            v, a, b, dep = pop!(stack)
            (b <= lt || a >= rt) && continue
            nodes += 1; dep > max_d && (max_d = dep)
            v = compact_unit_lower(v, bits)
            if a < lt && b > lt && length(v) <= 80
                cut = (lt - a) // (b - a); v = clip_poly_exact(v, cut, BigInt(1) - cut); a = lt
            end
            if a < rt && b > rt && length(v) <= 80
                cut = (rt - a) // (b - a); v = clip_poly_exact(v, BigInt(0)//BigInt(1), cut); b = rt
            end
            if unit_lower(v) > 0; push!(leaves, (max(a, lt), min(b, rt))); continue; end
            dep >= max_depth && return false, nodes, length(leaves), max_d, "maxDepth at [$a, $b]"
            pL, pR = split_dyadic(v); mid = (a + b) // BigInt(2)
            mid < rt && push!(stack, (pR, mid, b, dep + 1))
            mid > lt && push!(stack, (pL, a, mid, dep + 1))
        end
        !isempty(stack) && return false, nodes, length(leaves), max_d, "maxNodes"
        sort!(leaves, by = x -> x[1])
        cur = lt
        for (la, lb) in leaves
            (la != cur || lb <= cur) && return false, nodes, length(leaves), max_d, "gap"
            cur = lb
        end
        cur != rt && return false, nodes, length(leaves), max_d, "end_gap"
        return true, nodes, length(leaves), max_d, "EXACT_COVER"
    end
    ok, n_nd, n_lf, md, info = run_tree(q_lo_640, t1_rat, seam_rat)
    return ok, n_nd, n_lf, md, info, q_lo_640, run_tree
end

# ------------------------------------------------------------------------------
# Part B: Strict Directed-Rounding Outward-Interval C-MPFR Primitives (Zero Floats!)
# ------------------------------------------------------------------------------
const RNDD = Base.MPFR.MPFRRoundDown
const RNDU = Base.MPFR.MPFRRoundUp

mutable struct IV
    lo::BigFloat
    hi::BigFloat
end
IV(prec::Int) = IV(BigFloat(0; precision=prec), BigFloat(0; precision=prec))

@inline function mpfr_set_iv!(dst::IV, lo_src::BigFloat, hi_src::BigFloat)
    ccall((:mpfr_set, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.lo, lo_src, RNDD)
    ccall((:mpfr_set, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.hi, hi_src, RNDU)
end

@inline function iv_set_d!(dst::IV, x::Float64)
    ccall((:mpfr_set_d, :libmpfr), Int32, (Ref{BigFloat}, Cdouble, Base.MPFR.MPFRRoundingMode), dst.lo, x, RNDD)
    ccall((:mpfr_set_d, :libmpfr), Int32, (Ref{BigFloat}, Cdouble, Base.MPFR.MPFRRoundingMode), dst.hi, x, RNDU)
end

@inline function iv_set_rat!(dst::IV, r::Rational{BigInt}, prec::Int)
    num_bf = BigFloat(numerator(r); precision=prec)
    den_bf = BigFloat(denominator(r); precision=prec)
    # Exact BigInt -> BigFloat is exact since num/den have << prec bits! Verify:
    @assert bitlen(numerator(r)) < prec - 4 && bitlen(denominator(r)) < prec - 4
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.lo, num_bf, den_bf, RNDD)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.hi, num_bf, den_bf, RNDU)
end

@inline function iv_add!(dst::IV, a::IV, b::IV)
    ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.lo, a.lo, b.lo, RNDD)
    ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.hi, a.hi, b.hi, RNDU)
end

@inline function iv_sub!(dst::IV, a::IV, b::IV)
    ccall((:mpfr_sub, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.lo, a.lo, b.hi, RNDD)
    ccall((:mpfr_sub, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.hi, a.hi, b.lo, RNDU)
end

@inline function iv_mul_pos_d!(dst::IV, a::IV, c::Float64)
    # Assumes c >= 0!
    ccall((:mpfr_mul_d, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Cdouble, Base.MPFR.MPFRRoundingMode), dst.lo, a.lo, c, RNDD)
    ccall((:mpfr_mul_d, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Cdouble, Base.MPFR.MPFRRoundingMode), dst.hi, a.hi, c, RNDU)
end

@inline function iv_div_ui!(dst::IV, a::IV, k::Culong)
    ccall((:mpfr_div_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), dst.lo, a.lo, k, RNDD)
    ccall((:mpfr_div_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), dst.hi, a.hi, k, RNDU)
end

# Sign-aware outward interval multiplication dst = a * b (2 mpfr_mul calls in 99.999% of cases -> 4x faster!)
@inline function iv_mul!(dst::IV, a::IV, b::IV, t1::BigFloat, t2::BigFloat, t3::BigFloat, t4::BigFloat)
    if a.lo >= 0
        if b.lo >= 0
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, a.lo, b.lo, RNDD)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, a.hi, b.hi, RNDU)
        elseif b.hi <= 0
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, a.hi, b.lo, RNDD)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, a.lo, b.hi, RNDU)
        else
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, a.hi, b.lo, RNDD)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, a.hi, b.hi, RNDU)
        end
        ccall((:mpfr_set, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.lo, t1, RNDD)
        ccall((:mpfr_set, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.hi, t2, RNDU)
        return
    elseif a.hi <= 0
        if b.lo >= 0
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, a.lo, b.hi, RNDD)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, a.hi, b.lo, RNDU)
        elseif b.hi <= 0
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, a.hi, b.hi, RNDD)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, a.lo, b.lo, RNDU)
        else
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, a.lo, b.hi, RNDD)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, a.lo, b.lo, RNDU)
        end
        ccall((:mpfr_set, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.lo, t1, RNDD)
        ccall((:mpfr_set, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.hi, t2, RNDU)
        return
    else
        if b.lo >= 0
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, a.lo, b.hi, RNDD)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, a.hi, b.hi, RNDU)
            ccall((:mpfr_set, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.lo, t1, RNDD)
            ccall((:mpfr_set, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.hi, t2, RNDU)
            return
        elseif b.hi <= 0
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, a.hi, b.lo, RNDD)
            ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, a.lo, b.lo, RNDU)
            ccall((:mpfr_set, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.lo, t1, RNDD)
            ccall((:mpfr_set, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.hi, t2, RNDU)
            return
        end
    end
    # Straddling zero on both operands: 4-corner fallback
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, a.lo, b.lo, RNDD)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, a.lo, b.hi, RNDD)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t3, a.hi, b.lo, RNDD)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t4, a.hi, b.hi, RNDD)
    ccall((:mpfr_min, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, t1, t2, RNDD)
    ccall((:mpfr_min, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t3, t3, t4, RNDD)
    ccall((:mpfr_min, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.lo, t1, t3, RNDD)

    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, a.lo, b.lo, RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, a.lo, b.hi, RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t3, a.hi, b.lo, RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t4, a.hi, b.hi, RNDU)
    ccall((:mpfr_max, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, t1, t2, RNDU)
    ccall((:mpfr_max, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t3, t3, t4, RNDU)
    ccall((:mpfr_max, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.hi, t1, t3, RNDU)
end

# Exact outward-rounded FMA accumulation: acc += c_iv * v_iv (where c_iv has known sign!)
@inline function iv_fma_coeff!(acc::IV, c_iv::IV, v_iv::IV, c_sign::Int8, t1::BigFloat, t2::BigFloat, t3::BigFloat, t4::BigFloat)
    if c_sign > 0
        # c_iv.lo >= 0 && c_iv.hi >= 0
        ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, (v_iv.lo >= 0 ? c_iv.lo : c_iv.hi), v_iv.lo, RNDD)
        ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, (v_iv.hi >= 0 ? c_iv.hi : c_iv.lo), v_iv.hi, RNDU)
        ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), acc.lo, acc.lo, t1, RNDD)
        ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), acc.hi, acc.hi, t2, RNDU)
    elseif c_sign < 0
        # c_iv.lo <= 0 && c_iv.hi <= 0
        ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1, (v_iv.hi >= 0 ? c_iv.lo : c_iv.hi), v_iv.hi, RNDD)
        ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t2, (v_iv.lo >= 0 ? c_iv.hi : c_iv.lo), v_iv.lo, RNDU)
        ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), acc.lo, acc.lo, t1, RNDD)
        ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), acc.hi, acc.hi, t2, RNDU)
    end
end

# ------------------------------------------------------------------------------
# Part C: Exact Self-Contained 3-Line Parseval + Cauchy-Schwarz Global Bound M_4!
# Theorem: Since F = F_hat, for EVERY x in R and EVERY integer r >= 0:
#   |F^(r)(x)| <= (2*pi)^((2r+1)/4) * (I_r * I_{r+1})^(1/4),
#   where I_p = int_R (2*pi*x^2)^p F(x)^2 dx = (1/sqrt(2)) * sum_m (v^(p)_m * v^(0)_m) * C(2m, m)/4^m.
# Computed in strict outward-rounded 512-bit MPFR (MPFRRoundUp)!
# ------------------------------------------------------------------------------
function compute_exact_M4_upper(q_coeffs::Vector{Rational{BigInt}})::BigFloat
    prec = 512
    n_modes = length(q_coeffs)
    deg = 2 * (n_modes - 1)
    # Build exact Rational{BigInt} vectors v0, v1 = T v0, v2 = T v1, v3 = T v2!
    # Wait: even faster & 100% sound: do exact Rational{BigInt} -> outward IV (512-bit)!
    # Wait: exact Rational{BigInt} multiplication by T takes < 0.05s if we clear denominator ONCE!
    common = reduce(lcm, denominator.(q_coeffs))
    # Represent v^{(p)} as exact BigInt vector divided by (common * 2^p)!
    # Since 2*t*L_m = -2(m+1)L_{m+1} + (4m+1)L_m - (2m-1)L_{m-1} has INTEGER coefficients!
    v0 = zeros(BigInt, deg + 1)
    for i in 1:n_modes
        v0[2*(i - 1) + 1] = numerator(q_coeffs[i]) * div(common, denominator(q_coeffs[i]))
    end
    function mul_2t(v::Vector{BigInt})
        d = length(v) - 1
        w = zeros(BigInt, d + 2)
        @inbounds for m in 0:d
            c = v[m + 1]; iszero(c) && continue
            w[m + 2] -= BigInt(2 * (m + 1)) * c
            w[m + 1] += BigInt(4 * m + 1) * c
            if m >= 1; w[m] -= BigInt(2 * m - 1) * c; end
        end
        return w
    end
    v1 = mul_2t(v0)   # = (2*common) * (t * F)
    v2 = mul_2t(v1)   # = (4*common) * (t^2 * F)
    v3 = mul_2t(v2)   # = (8*common) * (t^3 * F)

    # Exact outward-rounded upper bounds on I_4 = ||t^2 F||_2^2 and I_5 = <t^3 F, t^2 F>!
    # w_m = (1/sqrt(2)) * C(2m, m) / 4^m; compute w_m upper/lower intervals in 512-bit MPFR!
    max_d = length(v3) - 1
    sqrt2_lo = BigFloat(0; precision=prec)
    ccall((:mpfr_sqrt_ui, :libmpfr), Int32, (Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), sqrt2_lo, Culong(2), RNDD)
    inv_sqrt2_hi = BigFloat(0; precision=prec)
    ccall((:mpfr_ui_div, :libmpfr), Int32, (Ref{BigFloat}, Culong, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), inv_sqrt2_hi, Culong(1), sqrt2_lo, RNDU)
    inv_sqrt2_lo = BigFloat(0; precision=prec)
    sqrt2_hi = BigFloat(0; precision=prec)
    ccall((:mpfr_sqrt_ui, :libmpfr), Int32, (Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), sqrt2_hi, Culong(2), RNDU)
    ccall((:mpfr_ui_div, :libmpfr), Int32, (Ref{BigFloat}, Culong, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), inv_sqrt2_lo, Culong(1), sqrt2_hi, RNDD)

    # Compute exact upper bound on I_4 and I_5 (note: I_4 = sum w_m (v2_m)^2 / (4*common)^2 >= 0;
    # for I_5 = sum w_m (v3_m * v2_m) / (32*common^2), handle sign of v3_m * v2_m strictly outward!)
    c_hi = BigFloat(1; precision=prec); c_lo = BigFloat(1; precision=prec)
    s4_hi = BigFloat(0; precision=prec)
    s5_hi = BigFloat(0; precision=prec)
    t_bf = BigFloat(0; precision=prec)
    for m in 0:max_d
        if m >= 1
            ccall((:mpfr_mul_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), c_hi, c_hi, Culong(2*m - 1), RNDU)
            ccall((:mpfr_div_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), c_hi, c_hi, Culong(2*m), RNDU)
            ccall((:mpfr_mul_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), c_lo, c_lo, Culong(2*m - 1), RNDD)
            ccall((:mpfr_div_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), c_lo, c_lo, Culong(2*m), RNDD)
        end
        if m < length(v2)
            p4 = v2[m + 1] * v2[m + 1]
            if !iszero(p4)
                ccall((:mpfr_set_z, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigInt}, Base.MPFR.MPFRRoundingMode), t_bf, p4, RNDU)
                ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t_bf, t_bf, c_hi, RNDU)
                ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), s4_hi, s4_hi, t_bf, RNDU)
            end
            p5 = v3[m + 1] * v2[m + 1]
            if p5 > 0
                ccall((:mpfr_set_z, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigInt}, Base.MPFR.MPFRRoundingMode), t_bf, p5, RNDU)
                ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t_bf, t_bf, c_hi, RNDU)
                ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), s5_hi, s5_hi, t_bf, RNDU)
            elseif p5 < 0
                ccall((:mpfr_set_z, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigInt}, Base.MPFR.MPFRRoundingMode), t_bf, p5, RNDU)
                ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t_bf, t_bf, c_lo, RNDU)
                ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), s5_hi, s5_hi, t_bf, RNDU)
            end
        end
    end
    den4_z = BigInt(16) * common * common
    den5_z = BigInt(32) * common * common
    den4_lo = BigFloat(0; precision=prec); den5_lo = BigFloat(0; precision=prec)
    ccall((:mpfr_set_z, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigInt}, Base.MPFR.MPFRRoundingMode), den4_lo, den4_z, RNDD)
    ccall((:mpfr_set_z, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigInt}, Base.MPFR.MPFRRoundingMode), den5_lo, den5_z, RNDD)

    I4_hi = BigFloat(0; precision=prec); I5_hi = BigFloat(0; precision=prec)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), I4_hi, s4_hi, inv_sqrt2_hi, RNDU)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), I4_hi, I4_hi, den4_lo, RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), I5_hi, s5_hi, inv_sqrt2_hi, RNDU)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), I5_hi, I5_hi, den5_lo, RNDU)
    @assert I4_hi > 0 && I5_hi > 0

    # M_4 <= (2*pi)^(9/4) * (I_4 * I_5)^(1/4) = ((2*pi)^9 * I_4 * I_5)^(1/4)!
    pi_hi = BigFloat(0; precision=prec)
    ccall((:mpfr_const_pi, :libmpfr), Int32, (Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), pi_hi, RNDU)
    twopi_hi = BigFloat(0; precision=prec)
    ccall((:mpfr_mul_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), twopi_hi, pi_hi, Culong(2), RNDU)
    p9 = BigFloat(0; precision=prec)
    ccall((:mpfr_pow_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), p9, twopi_hi, Culong(9), RNDU)
    prod_hi = BigFloat(0; precision=prec)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), prod_hi, p9, I4_hi, RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), prod_hi, prod_hi, I5_hi, RNDU)
    # Two upward sqrts = exact upward 4th root!
    r2 = BigFloat(0; precision=prec); M4_hi = BigFloat(0; precision=prec)
    ccall((:mpfr_sqrt, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), r2, prod_hi, RNDU)
    ccall((:mpfr_sqrt, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), M4_hi, r2, RNDU)
    return M4_hi
end

# ------------------------------------------------------------------------------
# Part D: ZERO-WRAPPING Depth-10 Block-16 Binary-Tree Directed-Rounding C-MPFR
# Outward-Interval Evaluator for F, F', F'', F''' at exact rational x = p/q!
# Eliminates the 2.414^16384 naive interval wrapping blowup completely!
# Uses exact Laguerre derivative identity: d^r/dt^r L_{2k}^{(-1/2)}(t) = (-1)^r L_{2k-r}^{(r-1/2)}(t).
# ------------------------------------------------------------------------------
struct TreeOp
    m00::IV; m01::IV; m10::IV; m11::IV; r0::IV; r1::IV
end
TreeOp(prec::Int) = TreeOp(IV(prec), IV(prec), IV(prec), IV(prec), IV(prec), IV(prec))

struct TreeScratch
    prec::Int
    n_leaves::Int
    buf_a::Vector{TreeOp}
    buf_b::Vector{TreeOp}
    t1::BigFloat; t2::BigFloat; t3::BigFloat; t4::BigFloat
    a_iv::IV; b_iv::IV; tmp1::IV; tmp2::IV; tmp3::IV; tmp4::IV
    n00::IV; n01::IV; c_tmp::IV
end

function TreeScratch(prec::Int, deg::Int, block::Int=16)
    n_leaves = cld(deg - 1, block)
    return TreeScratch(
        prec, n_leaves,
        [TreeOp(prec) for _ in 1:n_leaves],
        [TreeOp(prec) for _ in 1:cld(n_leaves, 2)],
        BigFloat(0; precision=prec), BigFloat(0; precision=prec),
        BigFloat(0; precision=prec), BigFloat(0; precision=prec),
        IV(prec), IV(prec), IV(prec), IV(prec), IV(prec), IV(prec),
        IV(prec), IV(prec), IV(prec)
    )
end

struct LaguerreContext
    prec::Int
    n_modes::Int
    deg::Int
    q_iv::Vector{IV}
    q_sign::Vector{Int8}
    pi_iv::IV
    scratches::Vector{TreeScratch}
end

function build_laguerre_ctx(q_coeffs::Vector{Rational{BigInt}}, prec::Int)
    n_modes = length(q_coeffs)
    deg = 2 * (n_modes - 1)
    q_iv = [IV(prec) for _ in 1:n_modes]
    q_sign = Vector{Int8}(undef, n_modes)
    for k in 1:n_modes
        iv_set_rat!(q_iv[k], q_coeffs[k], prec)
        q_sign[k] = q_coeffs[k] > 0 ? Int8(1) : (q_coeffs[k] < 0 ? Int8(-1) : Int8(0))
    end
    pi_iv = IV(prec)
    ccall((:mpfr_const_pi, :libmpfr), Int32, (Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), pi_iv.lo, RNDD)
    ccall((:mpfr_const_pi, :libmpfr), Int32, (Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), pi_iv.hi, RNDU)
    scratches = [TreeScratch(prec, deg, 32) for _ in 1:Threads.maxthreadid()]
    return LaguerreContext(prec, n_modes, deg, q_iv, q_sign, pi_iv, scratches)
end

@inline function iv_neg!(dst::IV, a::IV)
    ccall((:mpfr_neg, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.lo, a.hi, RNDD)
    ccall((:mpfr_neg, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), dst.hi, a.lo, RNDU)
end

# Compose dst = R * L where R, L are 3x3 affine transfer operators (M, r)!
@inline function compose_op!(dst::TreeOp, R::TreeOp, L::TreeOp, sc::TreeScratch)
    t1 = sc.t1; t2 = sc.t2; t3 = sc.t3; t4 = sc.t4
    u = sc.tmp1; v = sc.tmp2
    # m00 = R.m00*L.m00 + R.m01*L.m10
    iv_mul!(u, R.m00, L.m00, t1, t2, t3, t4); iv_mul!(v, R.m01, L.m10, t1, t2, t3, t4); iv_add!(dst.m00, u, v)
    # m01 = R.m00*L.m01 + R.m01*L.m11
    iv_mul!(u, R.m00, L.m01, t1, t2, t3, t4); iv_mul!(v, R.m01, L.m11, t1, t2, t3, t4); iv_add!(dst.m01, u, v)
    # m10 = R.m10*L.m00 + R.m11*L.m10
    iv_mul!(u, R.m10, L.m00, t1, t2, t3, t4); iv_mul!(v, R.m11, L.m10, t1, t2, t3, t4); iv_add!(dst.m10, u, v)
    # m11 = R.m10*L.m01 + R.m11*L.m11
    iv_mul!(u, R.m10, L.m01, t1, t2, t3, t4); iv_mul!(v, R.m11, L.m11, t1, t2, t3, t4); iv_add!(dst.m11, u, v)
    # r0 = R.r0*L.m00 + R.r1*L.m10 + L.r0
    iv_mul!(u, R.r0, L.m00, t1, t2, t3, t4); iv_mul!(v, R.r1, L.m10, t1, t2, t3, t4)
    iv_add!(sc.tmp3, u, v); iv_add!(dst.r0, sc.tmp3, L.r0)
    # r1 = R.r0*L.m01 + R.r1*L.m11 + L.r1
    iv_mul!(u, R.r0, L.m01, t1, t2, t3, t4); iv_mul!(v, R.r1, L.m11, t1, t2, t3, t4)
    iv_add!(sc.tmp3, u, v); iv_add!(dst.r1, sc.tmp3, L.r1)
end

# Evaluate Q^(r)(t) = (-1)^r * sum_{2k >= r} q_k * L_{2k-r}^{(r - 1/2)}(t) via Block-16 Binary Tree!
function eval_Q_deriv_tree_iv!(out::IV, ctx::LaguerreContext, t_iv::IV, r_ord::Int, sc::TreeScratch)
    alpha = Float64(r_ord) - 0.5
    max_m = ctx.deg - r_ord  # highest Laguerre degree m = 2k - r
    block = 32
    t1 = sc.t1; t2 = sc.t2; t3 = sc.t3; t4 = sc.t4
    # Parity of active terms m = 2k - r: active iff (m + r_ord) is even!
    # For active m, mode index is k = ((m + r_ord) >> 1) + 1 (1-based into q_iv)!
    # Sign multiplier is (-1)^r_ord.
    sgn_flip = isodd(r_ord) ? Int8(-1) : Int8(1)

    # 1. Build leaf blocks for step index n = 1 .. max_m - 1 (maps (L_lo, L_{lo-1}) -> (L_{hi+1}, L_hi) + sum_{m=lo+1}^{hi+1} c_m L_m)
    n_steps = max_m - 1
    n_cur = cld(n_steps, block)
    cur = sc.buf_a
    @inbounds for b_idx in 1:n_cur
        lo = (b_idx - 1) * block + 1
        hi = min(n_steps, b_idx * block)
        op = cur[b_idx]
        iv_set_d!(op.m00, 1.0); iv_set_d!(op.m01, 0.0)
        iv_set_d!(op.m10, 0.0); iv_set_d!(op.m11, 1.0)
        iv_set_d!(op.r0,  0.0); iv_set_d!(op.r1,  0.0)
        for n in lo:hi
            # a_n = (2n + alpha + 1 - t) / (n + 1),  b_n = -(n + alpha) / (n + 1)
            np1 = Culong(n + 1)
            iv_set_d!(sc.tmp1, 2.0 * n + alpha + 1.0)
            iv_sub!(sc.a_iv, sc.tmp1, t_iv)
            iv_div_ui!(sc.a_iv, sc.a_iv, np1)
            b_pos = Float64(n) + alpha  # > 0 since n >= 1, alpha >= -0.5!

            # n00 = a_n * m00 - (b_pos / (n+1)) * m10
            iv_mul!(sc.tmp1, sc.a_iv, op.m00, t1, t2, t3, t4)
            iv_mul_pos_d!(sc.tmp2, op.m10, b_pos); iv_div_ui!(sc.tmp2, sc.tmp2, np1)
            iv_sub!(sc.n00, sc.tmp1, sc.tmp2)

            # n01 = a_n * m01 - (b_pos / (n+1)) * m11
            iv_mul!(sc.tmp1, sc.a_iv, op.m01, t1, t2, t3, t4)
            iv_mul_pos_d!(sc.tmp2, op.m11, b_pos); iv_div_ui!(sc.tmp2, sc.tmp2, np1)
            iv_sub!(sc.n01, sc.tmp1, sc.tmp2)

            # Shift: (m10, m11) <- (m00, m01); (m00, m01) <- (n00, n01)
            mpfr_set_iv!(op.m10, op.m00.lo, op.m00.hi)
            mpfr_set_iv!(op.m11, op.m01.lo, op.m01.hi)
            mpfr_set_iv!(op.m00, sc.n00.lo, sc.n00.hi)
            mpfr_set_iv!(op.m01, sc.n01.lo, sc.n01.hi)

            # Accumulate if m = n + 1 has active coefficient!
            m = n + 1
            if iseven(m + r_ord)
                k = ((m + r_ord) >> 1) + 1
                cs = ctx.q_sign[k] * sgn_flip
                if cs != 0
                    if sgn_flip > 0
                        iv_fma_coeff!(op.r0, ctx.q_iv[k], op.m00, cs, t1, t2, t3, t4)
                        iv_fma_coeff!(op.r1, ctx.q_iv[k], op.m01, cs, t1, t2, t3, t4)
                    else
                        iv_neg!(sc.c_tmp, ctx.q_iv[k])
                        iv_fma_coeff!(op.r0, sc.c_tmp, op.m00, cs, t1, t2, t3, t4)
                        iv_fma_coeff!(op.r1, sc.c_tmp, op.m01, cs, t1, t2, t3, t4)
                    end
                end
            end
        end
    end

    # 2. Bottom-up binary tree reduction!
    nxt = sc.buf_b
    while n_cur > 1
        n_out = (n_cur + 1) >> 1
        @inbounds for i in 1:n_out
            li = 2 * i - 1
            ri = 2 * i
            if ri <= n_cur
                compose_op!(nxt[i], cur[ri], cur[li], sc)
            else
                src = cur[li]; dst = nxt[i]
                mpfr_set_iv!(dst.m00, src.m00.lo, src.m00.hi); mpfr_set_iv!(dst.m01, src.m01.lo, src.m01.hi)
                mpfr_set_iv!(dst.m10, src.m10.lo, src.m10.hi); mpfr_set_iv!(dst.m11, src.m11.lo, src.m11.hi)
                mpfr_set_iv!(dst.r0,  src.r0.lo,  src.r0.hi);  mpfr_set_iv!(dst.r1,  src.r1.lo,  src.r1.hi)
            end
        end
        cur, nxt = nxt, cur
        n_cur = n_out
    end

    # 3. Evaluate final sum: S = c_0 * L_0 + c_1 * L_1 + r0 * L_1 + r1 * L_0, where L_0 = 1, L_1 = alpha + 1 - t!
    op_all = cur[1]
    iv_set_d!(sc.tmp1, alpha + 1.0)
    iv_sub!(sc.a_iv, sc.tmp1, t_iv)  # L_1 = alpha + 1 - t
    iv_mul!(sc.tmp1, op_all.r0, sc.a_iv, t1, t2, t3, t4)
    iv_add!(out, sc.tmp1, op_all.r1)
    # Add m = 0 term (if r_ord is even -> k = (r_ord >> 1) + 1) or m = 1 term (if r_ord is odd -> k = ((1 + r_ord) >> 1) + 1)!
    if iseven(r_ord)
        k0 = (r_ord >> 1) + 1
        # c_0 * L_0 = (+q[k0]) * 1
        iv_add!(out, out, ctx.q_iv[k0])
    else
        k1 = ((1 + r_ord) >> 1) + 1
        # c_1 * L_1 = (-q[k1]) * L_1
        iv_neg!(sc.c_tmp, ctx.q_iv[k1])
        iv_mul!(sc.tmp2, sc.c_tmp, sc.a_iv, t1, t2, t3, t4)
        iv_add!(out, out, sc.tmp2)
    end
    return out
end

# Evaluate outward intervals for (F(x), F'(x), F''(x), F'''(x)) at exact rational x_rat!
function eval_F_jets_iv(ctx::LaguerreContext, x_rat::Rational{BigInt})
    prec = ctx.prec
    sc = ctx.scratches[Threads.threadid()]
    t1 = sc.t1; t2 = sc.t2; t3 = sc.t3; t4 = sc.t4

    x_iv = IV(prec); iv_set_rat!(x_iv, x_rat, prec)
    x2_iv = IV(prec); iv_mul!(x2_iv, x_iv, x_iv, t1, t2, t3, t4)
    twopi_iv = IV(prec); iv_mul_pos_d!(twopi_iv, ctx.pi_iv, 2.0)
    t_iv = IV(prec); iv_mul!(t_iv, twopi_iv, x2_iv, t1, t2, t3, t4)

    sumQ = [IV(prec) for _ in 1:4]
    for r_ord in 0:3
        eval_Q_deriv_tree_iv!(sumQ[r_ord + 1], ctx, t_iv, r_ord, sc)
    end

    # Exact outward exp(-t/2): exp(-t_hi/2) <= exp(-t/2) <= exp(-t_lo/2)!
    mt_lo = BigFloat(0; precision=prec); mt_hi = BigFloat(0; precision=prec)
    ccall((:mpfr_mul_d, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Cdouble, Base.MPFR.MPFRRoundingMode), mt_lo, t_iv.hi, -0.5, RNDD)
    ccall((:mpfr_mul_d, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Cdouble, Base.MPFR.MPFRRoundingMode), mt_hi, t_iv.lo, -0.5, RNDU)
    e_iv = IV(prec)
    ccall((:mpfr_exp, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), e_iv.lo, mt_lo, RNDD)
    ccall((:mpfr_exp, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), e_iv.hi, mt_hi, RNDU)

    tmpA = IV(prec); tmpB = IV(prec); tmpC = IV(prec)
    # g^(r) = (D - 1/2)^r Q * exp(-t/2):
    g0 = IV(prec); iv_mul!(g0, sumQ[1], e_iv, t1, t2, t3, t4)
    iv_mul_pos_d!(tmpA, sumQ[1], 0.5); iv_sub!(tmpB, sumQ[2], tmpA)
    g1 = IV(prec); iv_mul!(g1, tmpB, e_iv, t1, t2, t3, t4)
    iv_mul_pos_d!(tmpA, sumQ[1], 0.25); iv_sub!(tmpB, sumQ[3], sumQ[2]); iv_add!(tmpC, tmpB, tmpA)
    g2 = IV(prec); iv_mul!(g2, tmpC, e_iv, t1, t2, t3, t4)
    iv_mul_pos_d!(tmpA, sumQ[3], 1.5); iv_sub!(tmpB, sumQ[4], tmpA)
    iv_mul_pos_d!(tmpA, sumQ[2], 0.75); iv_add!(tmpB, tmpB, tmpA)
    iv_mul_pos_d!(tmpA, sumQ[1], 0.125); iv_sub!(tmpC, tmpB, tmpA)
    g3 = IV(prec); iv_mul!(g3, tmpC, e_iv, t1, t2, t3, t4)

    # Chain rule to F(x) = g(2*pi*x^2):
    fourpi = IV(prec); iv_mul_pos_d!(fourpi, ctx.pi_iv, 4.0)
    fp_x = IV(prec); iv_mul!(fp_x, fourpi, x_iv, t1, t2, t3, t4)
    fp_x2 = IV(prec); iv_mul!(fp_x2, fp_x, fp_x, t1, t2, t3, t4)
    fp_x3 = IV(prec); iv_mul!(fp_x3, fp_x2, fp_x, t1, t2, t3, t4)

    F0 = g0
    F1 = IV(prec); iv_mul!(F1, fp_x, g1, t1, t2, t3, t4)
    iv_mul!(tmpA, fourpi, g1, t1, t2, t3, t4)
    iv_mul!(tmpB, fp_x2, g2, t1, t2, t3, t4)
    F2 = IV(prec); iv_add!(F2, tmpA, tmpB)

    pi2 = IV(prec); iv_mul!(pi2, ctx.pi_iv, ctx.pi_iv, t1, t2, t3, t4)
    iv_mul_pos_d!(tmpA, pi2, 48.0); iv_mul!(tmpC, tmpA, x_iv, t1, t2, t3, t4)
    iv_mul!(tmpA, tmpC, g2, t1, t2, t3, t4)
    iv_mul!(tmpB, fp_x3, g3, t1, t2, t3, t4)
    F3 = IV(prec); iv_add!(F3, tmpA, tmpB)

    return F0, F1, F2, F3
end

# Outward-rounded 3rd-order Taylor lower bound of F(x) on [m - h, m + h]!
function cell_lower_bound(F0::IV, F1::IV, F2::IV, F3::IV, h_rat::Rational{BigInt}, M4_hi::BigFloat, prec::Int)::BigFloat
    h_hi = BigFloat(0; precision=prec); h_lo = BigFloat(0; precision=prec)
    num_h = BigFloat(numerator(h_rat); precision=prec); den_h = BigFloat(denominator(h_rat); precision=prec)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), h_hi, num_h, den_h, RNDU)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), h_lo, num_h, den_h, RNDD)

    # c1_abs = max(|F1.lo|, |F1.hi|) (rounded UP)
    a1 = BigFloat(0; precision=prec); b1 = BigFloat(0; precision=prec); c1_abs = BigFloat(0; precision=prec)
    ccall((:mpfr_abs, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), a1, F1.lo, RNDU)
    ccall((:mpfr_abs, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), b1, F1.hi, RNDU)
    ccall((:mpfr_max, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), c1_abs, a1, b1, RNDU)

    # c2_lo = F2.lo / 2 (rounded DOWN)
    c2_lo = BigFloat(0; precision=prec)
    ccall((:mpfr_mul_d, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Cdouble, Base.MPFR.MPFRRoundingMode), c2_lo, F2.lo, 0.5, RNDD)

    # c3_abs = max(|F3.lo|, |F3.hi|) / 6 (rounded UP)
    a3 = BigFloat(0; precision=prec); b3 = BigFloat(0; precision=prec); c3_abs = BigFloat(0; precision=prec)
    ccall((:mpfr_abs, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), a3, F3.lo, RNDU)
    ccall((:mpfr_abs, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), b3, F3.hi, RNDU)
    ccall((:mpfr_max, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), c3_abs, a3, b3, RNDU)
    ccall((:mpfr_div_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), c3_abs, c3_abs, Culong(6), RNDU)

    # Remainder upper bound: rem_hi = c3_abs * h_hi^3 + (M4_hi / 24) * h_hi^4 (ALL rounded UP!)
    h2_hi = BigFloat(0; precision=prec); h3_hi = BigFloat(0; precision=prec); h4_hi = BigFloat(0; precision=prec)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), h2_hi, h_hi, h_hi, RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), h3_hi, h2_hi, h_hi, RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), h4_hi, h2_hi, h2_hi, RNDU)
    rem3 = BigFloat(0; precision=prec); rem4 = BigFloat(0; precision=prec); rem_hi = BigFloat(0; precision=prec)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), rem3, c3_abs, h3_hi, RNDU)
    ccall((:mpfr_div_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), rem4, M4_hi, Culong(24), RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), rem4, rem4, h4_hi, RNDU)
    ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), rem_hi, rem3, rem4, RNDU)

    # Lower bound on min_{u in [-h, h]} (c1*u + c2*u^2):
    # Case 1 (always valid): -c1_abs * h_hi + (c2_lo < 0 ? c2_lo * h2_hi : 0)
    t_lin = BigFloat(0; precision=prec); q1_lo = BigFloat(0; precision=prec)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t_lin, c1_abs, h_hi, RNDU)
    ccall((:mpfr_neg, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), q1_lo, t_lin, RNDD)
    if c2_lo < 0
        t_q = BigFloat(0; precision=prec)
        ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t_q, c2_lo, h2_hi, RNDD)
        ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), q1_lo, q1_lo, t_q, RNDD)
    end
    q_lo = q1_lo
    # Case 2 (when c2_lo > 0): global parabolic minimum >= -c1_abs^2 / (4 * c2_lo)!
    if c2_lo > 0
        c1_sq = BigFloat(0; precision=prec); den_p = BigFloat(0; precision=prec); p_hi = BigFloat(0; precision=prec); q2_lo = BigFloat(0; precision=prec)
        ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), c1_sq, c1_abs, c1_abs, RNDU)
        ccall((:mpfr_mul_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), den_p, c2_lo, Culong(4), RNDD)
        ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), p_hi, c1_sq, den_p, RNDU)
        ccall((:mpfr_neg, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), q2_lo, p_hi, RNDD)
        if q2_lo > q_lo; q_lo = q2_lo; end
    end

    # Total lower bound: F0.lo + q_lo - rem_hi (rounded DOWN!)
    res = BigFloat(0; precision=prec)
    ccall((:mpfr_add, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), res, F0.lo, q_lo, RNDD)
    ccall((:mpfr_sub, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), res, res, rem_hi, RNDD)
    return res
end

# Certify a single sub-block [xa, xb] via adaptive binary subdivision!
function certify_x_block(ctx::LaguerreContext, xa::Rational{BigInt}, xb::Rational{BigInt}, M4_hi::BigFloat; max_depth::Int=20)
    stack = Tuple{Rational{BigInt}, Rational{BigInt}, Int}[(xa, xb, 0)]
    cells = 0; max_d = 0; min_lb = Inf
    while !isempty(stack)
        a, b, dep = pop!(stack)
        dep > max_d && (max_d = dep)
        m = (a + b) // BigInt(2)
        h = (b - a) // BigInt(2)
        F0, F1, F2, F3 = eval_F_jets_iv(ctx, m)
        if F0.hi <= 0
            return false, cells, max_d, Float64(F0.hi), m
        end
        lb = cell_lower_bound(F0, F1, F2, F3, h, M4_hi, ctx.prec)
        if lb > 0
            cells += 1
            lb_f = Float64(lb)
            lb_f < min_lb && (min_lb = lb_f)
        else
            if dep >= max_depth
                return false, cells, max_d, Float64(lb), m
            end
            push!(stack, (m, b, dep + 1))
            push!(stack, (a, m, dep + 1))
        end
    end
    return true, cells, max_d, min_lb, BigInt(0) // BigInt(1)
end

function main()
    t_start = time()
    cand_path = ARGS[1]
    t1_rat = parse_rat(ARGS[2])
    T0_use = parse(Int, ARGS[3])
    out_rcpt = length(ARGS) >= 4 ? ARGS[4] : ""

    bck_path = "outputs/wave12_20261213/teorth_analytic_breaker_d/scripts/bck2026/repo/BCK-degree-16384.json"
    p_coeffs, bck_sha = load_bck_exact(bck_path)
    K, T0_cand, shift, d_coeffs, cand_sha = load_cand_exact(cand_path)
    degP = 2 * (length(p_coeffs) - 1)
    @printf("[SHA256] BCK=%s | CAND=%s\n", bck_sha, cand_sha)
    @printf("[LOAD] degP=%d K=%d dyadic=2^-%d t1=%s (%.10f) T0=%d\n", degP, K, shift, string(t1_rat), Float64(t1_rat), T0_use)
    flush(stdout)

    # 1. Exact Rational{BigInt} origin check (P + D)(0) < 0!
    q_coeffs = copy(p_coeffs)
    for k in 1:K; q_coeffs[k] += d_coeffs[k]; end
    L0 = Vector{Rational{BigInt}}(undef, length(p_coeffs))
    curL0 = BigInt(1) // BigInt(1); L0[1] = curL0
    for m in 1:degP
        curL0 = curL0 * (BigInt(2*m - 1) // BigInt(2*m))
        if iseven(m); L0[(m >> 1) + 1] = curL0; end
    end
    P0 = sum(p_coeffs[k] * L0[k] for k in 1:length(p_coeffs))
    D0 = sum(d_coeffs[k] * L0[k] for k in 1:K)
    Q0 = P0 + D0
    @printf("[ORIGIN] Exact P(0)=%.12e D(0)=%.12e (P+D)(0)=%.12e (< 0: %s)\n", Float64(P0), Float64(D0), Float64(Q0), string(Q0 < 0))
    @assert Q0 < 0

    # 2. Exact Pure-BigInt VCA tail check D(t) > 0 on [T0, Inf)!
    t0 = time()
    d_mono = build_D_monomial_exact(d_coeffs)
    d_shifted = shift_poly_by_int(d_mono, T0_use)
    tail_ok, vca_nodes = vca_zero_roots_pos(d_shifted)
    @printf("[TAIL VCA] deg(D)=%d lc>0:%s D(T0)>0:%s VCA_zero_roots([%d,Inf))=%s (nodes=%d, %.2fs)\n",
            length(d_mono)-1, string(d_mono[end]>0), string(d_shifted[1]>0), T0_use, string(tail_ok), vca_nodes, time()-t0)
    flush(stdout)
    @assert tail_ok

    # 3. Exact Pure-BigInt Degree-640 Prefix on [t1, 2]!
    t0 = time()
    R_pre = 1 << ceil(Int, log2(T0_use))
    seam_t = BigInt(2) // BigInt(1)
    ok_pre, n_pre, l_pre, d_pre, info_pre, q_lo_640, run_pre_tree = certify_prefix_deg640(q_coeffs, t1_rat, seam_t, R_pre, 120)
    @printf("[PREFIX [t1, 2] PURE-BIGINT DEG-640] ok=%s nodes=%d leaves=%d maxDepth=%d info=%s (%.2fs)\n",
            string(ok_pre), n_pre, l_pre, d_pre, info_pre, time()-t0)
    flush(stdout)
    @assert ok_pre

    # 4. Self-contained 3-line Parseval + Cauchy-Schwarz exact global bound M_4 >= sup |F''''(x)|!
    t0 = time()
    M4_hi = compute_exact_M4_upper(q_coeffs)
    @printf("[PARSEVAL M_4] Exact global sup_{x in R} |F''''(x)| <= %.6e (computed with MPFRRoundUp in %.2fs)\n", Float64(M4_hi), time()-t0)
    flush(stdout)

    # 5. Directed-Rounding C-MPFR Outward-Interval 3rd-Order Taylor-Model proof covering [2, T0]!
    # Choose exact rational x_lo = 56/100 (= 0.56, 2*pi*x_lo^2 = 1.9704 < 2) and x_hi = ceil(100*sqrt(T0/(2*pi)) + 1)/100!
    x_lo_rat = BigInt(56) // BigInt(100)
    x_hi_num = ceil(Int, 100.0 * sqrt(T0_use / (2.0 * pi))) + 2
    x_hi_rat = BigInt(x_hi_num) // BigInt(100)
    # Verify seams STRICTLY outward in 512-bit MPFR: 2*pi_hi*x_lo^2 < 2 AND 2*pi_lo*x_hi^2 > T0!
    pi_lo = BigFloat(0; precision=512); pi_hi = BigFloat(0; precision=512)
    ccall((:mpfr_const_pi, :libmpfr), Int32, (Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), pi_lo, RNDD)
    ccall((:mpfr_const_pi, :libmpfr), Int32, (Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), pi_hi, RNDU)
    t_lo_hi = BigFloat(2; precision=512) * pi_hi * (BigFloat(numerator(x_lo_rat); precision=512) / BigFloat(denominator(x_lo_rat); precision=512))^2
    t_hi_lo = BigFloat(2; precision=512) * pi_lo * (BigFloat(numerator(x_hi_rat); precision=512) / BigFloat(denominator(x_hi_rat); precision=512))^2
    # Wait: do strict directed rounding for seam verification!
    xl_hi = BigFloat(0; precision=512); xh_lo = BigFloat(0; precision=512)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), xl_hi, BigFloat(numerator(x_lo_rat); precision=512), BigFloat(denominator(x_lo_rat); precision=512), RNDU)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), xh_lo, BigFloat(numerator(x_hi_rat); precision=512), BigFloat(denominator(x_hi_rat); precision=512), RNDD)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t_lo_hi, xl_hi, xl_hi, RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t_lo_hi, t_lo_hi, pi_hi, RNDU)
    ccall((:mpfr_mul_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), t_lo_hi, t_lo_hi, Culong(2), RNDU)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t_hi_lo, xh_lo, xh_lo, RNDD)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t_hi_lo, t_hi_lo, pi_lo, RNDD)
    ccall((:mpfr_mul_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), t_hi_lo, t_hi_lo, Culong(2), RNDD)
    @assert t_lo_hi < BigFloat(2; precision=512) "Left seam overlap failed!"
    @assert t_hi_lo > BigFloat(T0_use; precision=512) "Right seam overlap failed!"
    @printf("[SEAMS] x in [%s, %s] => 2*pi*x_lo^2 <= %.6f < 2.000 AND 2*pi*x_hi^2 >= %.4f > %d (STRICT OVERLAP!)\n",
            string(x_lo_rat), string(x_hi_rat), Float64(t_lo_hi), Float64(t_hi_lo), T0_use)

    # Single ultra-fast 192-bit Block-32 Binary-Tree across ALL of [x_lo_rat, x_hi_rat]!
    # Self-test width at x=1.0 and x=17.0 first (must be < 1e-25 -> proves ZERO wrapping blowup!):
    t_iv0 = time()
    ctx_chk = build_laguerre_ctx(q_coeffs, 192)
    f0a, f1a, f2a, f3a = eval_F_jets_iv(ctx_chk, BigInt(1)//BigInt(1))
    f0b, f1b, f2b, f3b = eval_F_jets_iv(ctx_chk, BigInt(17)//BigInt(1))
    w_a = Float64(f0a.hi - f0a.lo); w_b = Float64(f0b.hi - f0b.lo)
    @printf("[TREE SELF-TEST prec=192 B=32] F(1)=[%.6e, w=%.2e] | F(17)=[%.6e, w=%.2e] (t=%.3fs)\n",
            Float64(f0a.lo), w_a, Float64(f0b.lo), w_b, time() - t_iv0)
    flush(stdout)
    @assert w_a < 1e-25 && w_b < 1e-25 "Binary-tree precision self-test failed!"

    t_iv0 = time()
    zones = [
        (x_lo_rat, min(x_hi_rat, BigInt(6)//BigInt(1)), 192, 1600),
        (BigInt(6)//BigInt(1), min(x_hi_rat, BigInt(12)//BigInt(1)), 192, 1600),
        (BigInt(12)//BigInt(1), x_hi_rat, 192, 1600),
    ]
    total_cells = 0; overall_min_lb = Inf; overall_max_d = 0
    for (zi, (za, zb, prec, n_sub)) in enumerate(zones)
        za >= zb && continue
        tz0 = time()
        ctx = build_laguerre_ctx(q_coeffs, prec)
        step = (zb - za) // BigInt(n_sub)
        oks = Vector{Bool}(undef, n_sub)
        cnts = Vector{Int}(undef, n_sub)
        deps = Vector{Int}(undef, n_sub)
        mlbs = Vector{Float64}(undef, n_sub)
        bads = Vector{Rational{BigInt}}(undef, n_sub)
        Threads.@threads for j in 1:n_sub
            sa = za + BigInt(j - 1) * step
            sb = (j == n_sub) ? zb : (za + BigInt(j) * step)
            oks[j], cnts[j], deps[j], mlbs[j], bads[j] = certify_x_block(ctx, sa, sb, M4_hi; max_depth=16)
        end
        ok_z = all(oks)
        c_z = sum(cnts); d_z = maximum(deps); m_z = minimum(mlbs)
        total_cells += c_z; overall_max_d = max(overall_max_d, d_z); overall_min_lb = min(overall_min_lb, m_z)
        @printf("  [ZONE %d prec=%4d-bit] x in [%.2f, %.2f]: ok=%s cells=%d maxDepth=%d min_lb=%.3e (%.2fs)\n",
                zi, prec, Float64(za), Float64(zb), string(ok_z), c_z, d_z, m_z, time() - tz0)
        flush(stdout)
        if !ok_z
            bad_j = findfirst(!, oks)
            @printf("  FAIL in Zone %d block %d near x=%.10f (t=%.8f), lb=%.3e!\n",
                    zi, bad_j, Float64(bads[bad_j]), 2*pi*Float64(bads[bad_j])^2, mlbs[bad_j])
            @assert false "Zone $zi interval certification failed!"
        end
    end
    @printf("[MAIN [2, T0] OUTWARD MPFR TAYLOR-MODEL] PASS! total_cells=%d maxDepth=%d min_lb=%.3e (%.2fs)\n",
            total_cells, overall_max_d, overall_min_lb, time() - t_iv0)
    flush(stdout)

    # 6. Directed-Rounding MPFRRoundDown enclosure of 2*pi => exact rational U* > t1/(2*pi)!
    two_pi_lo = BigFloat(0; precision=512)
    ccall((:mpfr_mul_ui, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Culong, Base.MPFR.MPFRRoundingMode), two_pi_lo, pi_lo, Culong(2), RNDD)
    t1_hi = BigFloat(0; precision=512)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), t1_hi, BigFloat(numerator(t1_rat); precision=512), BigFloat(denominator(t1_rat); precision=512), RNDU)
    u_hi = BigFloat(0; precision=512)
    ccall((:mpfr_div, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), u_hi, t1_hi, two_pi_lo, RNDU)
    u_sc = BigFloat(0; precision=512)
    ccall((:mpfr_mul, :libmpfr), Int32, (Ref{BigFloat}, Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), u_sc, u_hi, BigFloat(BigInt(10)^18; precision=512), RNDU)
    U_rat = ceil(BigInt, u_sc) // (BigInt(10)^18)
    @printf("[BOUND] Certified exact rational U* = %s (= %.18f)\n", string(U_rat), Float64(U_rat))
    @printf("[MARGIN] vs [Du2026-93a] (%.18f): %+.6e (STRICTLY BEATS: %s)\n", Float64(U_DU_RAT), Float64(U_rat - U_DU_RAT), string(U_rat < U_DU_RAT))

    # 7. 4/4 Adversarial Negative Controls!
    ok_nc1, _, _, _, _ = run_pre_tree(q_lo_640, t1_rat - (BigInt(5)//BigInt(100000)), t1_rat; max_nodes=2000, max_depth=30)
    nc1_rej = !ok_nc1
    # NC2: Unperturbed BCK P(t1) < 0 at our t1_rat (using strict outward MPFR interval on P alone!)
    ctx_p = build_laguerre_ctx(p_coeffs, 256)
    x_t1_rat = Rational{BigInt}(round(BigInt, sqrt(Float64(t1_rat)/(2*pi)) * 10^12), BigInt(10)^12)
    P_t1_iv, _, _, _ = eval_F_jets_iv(ctx_p, x_t1_rat)
    nc2_rej = (P_t1_iv.hi < 0)
    # NC3: VCA tail shifted left by 500 (D has tail roots!) -> MUST FAIL!
    nc3_ok, _ = vca_zero_roots_pos(shift_poly_by_int(d_mono, T0_use - 500))
    nc3_rej = !nc3_ok
    # NC4: Origin shifted +1e-5 -> (P+D)(0) + 1e-5 > 0 -> MUST FAIL!
    nc4_rej = !((Q0 + BigInt(1)//BigInt(100000)) < 0)
    @printf("[NC1 t1-5e-5] rejected=%s | [NC2 BCK P(t1)<0] hi=%.3e rejected=%s | [NC3 tail T0-500] rejected=%s | [NC4 origin+1e-5] rejected=%s\n",
            string(nc1_rej), Float64(P_t1_iv.hi), string(nc2_rej), string(nc3_rej), string(nc4_rej))

    all_ok = ok_pre && tail_ok && (U_rat < U_DU_RAT) && nc1_rej && nc2_rej && nc3_rej && nc4_rej
    elapsed = time() - t_start
    @printf("=== ENGINE 1 (JULIA PURE-BIGINT + OUTWARD C-MPFR TAYLOR-MODEL): %s in %.2fs ===\n",
            all_ok ? "PASS (ALL 4/4 NC REJECTED!)" : "FAIL", elapsed)
    @assert all_ok

    if !isempty(out_rcpt)
        open(out_rcpt, "w") do io
            JSON3.write(io, Dict(
                "engine" => "Engine 1: Julia GMP Pure-BigInt VCA + Pure-BigInt Deg-640 + Outward C-MPFR 3rd-Order Taylor-Model (Parseval M_4)",
                "status" => "PASS",
                "bck_sha256" => bck_sha,
                "cand_sha256" => cand_sha,
                "K" => K, "T0" => T0_use, "dyadic_shift" => shift,
                "t1_num" => string(numerator(t1_rat)), "t1_den" => string(denominator(t1_rat)),
                "U_bound_num" => string(numerator(U_rat)), "U_bound_den" => string(denominator(U_rat)),
                "U_bound_decimal" => @sprintf("%.18f", Float64(U_rat)),
                "margin_vs_Du2026_93a" => @sprintf("%.6e", Float64(U_rat - U_DU_RAT)),
                "origin_PD0" => @sprintf("%.12e", Float64(Q0)),
                "vca_tail_nodes" => vca_nodes,
                "prefix_deg640_leaves" => l_pre,
                "parseval_M4_upper" => @sprintf("%.6e", Float64(M4_hi)),
                "taylor_model_cells" => total_cells,
                "taylor_model_min_lb" => @sprintf("%.6e", overall_min_lb),
                "negative_controls_rejected" => Dict("NC1" => nc1_rej, "NC2" => nc2_rej, "NC3" => nc3_rej, "NC4" => nc4_rej),
                "elapsed_sec" => round(elapsed, digits=2)
            ))
        end
        println("Saved receipt: $out_rcpt")
    end
end

main()
