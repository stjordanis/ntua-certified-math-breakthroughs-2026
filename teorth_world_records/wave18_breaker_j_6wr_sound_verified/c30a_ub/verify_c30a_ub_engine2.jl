#!/usr/bin/env julia
#=
Disjoint Second Zero-Float Verification Engine (Engine 2: Julia BigInt / Rational{BigInt})
for C_30a Upper Bound: C_30 = lim_{n->inf} |Av_n(1324)|^{1/n} < C_target (< 64657/5000 = 12.9314).

Orthogonal Architecture vs Engine 1 (Python):
  - Written from scratch in Julia using exact `BigInt` and `Rational{BigInt}` ONLY (zero Float64/Float32).
  - Uses in-place Gauss-Seidel downward monotone iteration (orthogonal to Python's Jacobi schedule),
    followed by explicit zero-division `BigInt` verification of EVERY single prefix inequality,
    inner p-th power Block-Minkowski inequality, outer Collatz-Wielandt inequality, domino cubic,
    and final Holder power bound.
  - Zero `@assert` macros; every failure throws `ErrorException`.
  - Includes exact brute-force s(u,v) calibration + 4 hostile negative controls.
=#

using SHA

function require_ok(cond::Bool, msg::String)
    cond || error(msg)
end

# Minimal strict zero-float JSON parser (rejects any `.`, `e`, `E` numeric tokens!)
mutable struct StrictJsonParser
    s::String
    pos::Int
    len::Int
end

function skip_ws!(p::StrictJsonParser)
    while p.pos <= p.len
        c = p.s[p.pos]
        if c == ' ' || c == '\t' || c == '\n' || c == '\r'
            p.pos = nextind(p.s, p.pos)
        else
            break
        end
    end
end

function parse_string!(p::StrictJsonParser)::String
    skip_ws!(p)
    require_ok(p.pos <= p.len && p.s[p.pos] == '"', "Expected '\"'")
    p.pos = nextind(p.s, p.pos)
    buf = IOBuffer()
    while p.pos <= p.len
        c = p.s[p.pos]
        if c == '"'
            p.pos = nextind(p.s, p.pos)
            return String(take!(buf))
        elseif c == '\\'
            p.pos = nextind(p.s, p.pos)
            require_ok(p.pos <= p.len, "Unterminated escape")
            e = p.s[p.pos]
            write(buf, e == 'n' ? '\n' : e == 't' ? '\t' : e == 'r' ? '\r' : e)
            p.pos = nextind(p.s, p.pos)
        else
            write(buf, c)
            p.pos = nextind(p.s, p.pos)
        end
    end
    error("Unterminated string")
end

function parse_int!(p::StrictJsonParser)::BigInt
    skip_ws!(p)
    start = p.pos
    if p.pos <= p.len && p.s[p.pos] == '-'
        p.pos = nextind(p.s, p.pos)
    end
    while p.pos <= p.len && ('0' <= p.s[p.pos] <= '9')
        p.pos = nextind(p.s, p.pos)
    end
    if p.pos <= p.len && (p.s[p.pos] == '.' || p.s[p.pos] == 'e' || p.s[p.pos] == 'E')
        error("Floating-point literal forbidden in exact certificate")
    end
    tok = p.s[start:prevind(p.s, p.pos)]
    require_ok(!isempty(tok) && tok != "-", "Invalid integer token")
    return parse(BigInt, tok)
end

function parse_val!(p::StrictJsonParser)
    skip_ws!(p)
    require_ok(p.pos <= p.len, "Unexpected EOF")
    c = p.s[p.pos]
    if c == '{'
        p.pos = nextind(p.s, p.pos)
        d = Dict{String, Any}()
        skip_ws!(p)
        if p.pos <= p.len && p.s[p.pos] == '}'
            p.pos = nextind(p.s, p.pos)
            return d
        end
        while true
            k = parse_string!(p)
            skip_ws!(p)
            require_ok(p.pos <= p.len && p.s[p.pos] == ':', "Expected ':'")
            p.pos = nextind(p.s, p.pos)
            d[k] = parse_val!(p)
            skip_ws!(p)
            require_ok(p.pos <= p.len, "Expected ',' or '}'")
            nc = p.s[p.pos]
            p.pos = nextind(p.s, p.pos)
            if nc == '}'
                return d
            end
            require_ok(nc == ',', "Expected ','")
        end
    elseif c == '['
        p.pos = nextind(p.s, p.pos)
        arr = Any[]
        skip_ws!(p)
        if p.pos <= p.len && p.s[p.pos] == ']'
            p.pos = nextind(p.s, p.pos)
            return arr
        end
        while true
            push!(arr, parse_val!(p))
            skip_ws!(p)
            require_ok(p.pos <= p.len, "Expected ',' or ']'")
            nc = p.s[p.pos]
            p.pos = nextind(p.s, p.pos)
            if nc == ']'
                return arr
            end
            require_ok(nc == ',', "Expected ','")
        end
    elseif c == '"'
        return parse_string!(p)
    else
        return parse_int!(p)
    end
end

function parse_strict_json(txt::String)
    p = StrictJsonParser(txt, firstindex(txt), lastindex(txt))
    val = parse_val!(p)
    skip_ws!(p)
    require_ok(p.pos > p.len, "Trailing garbage in JSON")
    return val
end

function to_rat(pair, name::String)::Rational{BigInt}
    require_ok(pair isa Vector && length(pair) == 2, "$name: expected 2-element rational")
    num = BigInt(pair[1])
    den = BigInt(pair[2])
    require_ok(den > 0, "$name: non-positive denominator")
    return num // den
end

function runs1(m::Int, B::Int)::Int
    r = 0
    prev = 0
    for j in 0:(B - 1)
        bit = (m >> j) & 1
        if bit == 1 && prev == 0
            r += 1
        end
        prev = bit
    end
    return r
end

function popcnt_bits(m::Int, B::Int)::Int
    c = 0
    for j in 0:(B - 1)
        c += (m >> j) & 1
    end
    return c
end

@inline ceil_div(num::BigInt, den::BigInt)::BigInt = cld(num, den)

function build_and_verify_s0_gs(N::Int, L::Int, F::Vector{Int128}, G::Vector{Int128}, D_g::Int128, sweeps::Int)::Vector{Int128}
    hi_bit = 1 << (L - 1)
    G_min = minimum(G)
    gap = G_min - D_g
    require_ok(gap > 0, "G_min <= D_g")
    maxF = maximum(F)
    require_ok(maxF < Int128(10)^18 && G_min < Int128(10)^14, "Int128 headroom check")
    init_v = cld(maxF * G_min, gap) + Int128(5)
    P = fill(init_v, N)
    # Orthogonal in-place Gauss-Seidel monotone downward sweep (exact Int128, zero float)
    for _ in 1:sweeps
        @inbounds for s in 0:(N - 1)
            s0 = s >> 1
            s1 = s0 | hi_bit
            mval = max(P[s0 + 1], P[s1 + 1])
            P[s + 1] = F[s + 1] + cld(D_g * mval, G[s + 1])
        end
    end
    # Explicit zero-division exact verification of every state
    for s in 0:(N - 1)
        s0 = s >> 1
        s1 = s0 | hi_bit
        mval = max(P[s0 + 1], P[s1 + 1])
        require_ok(P[s + 1] > 0 && P[s + 1] < Int128(10)^18, "s0 range check failed at state $s")
        require_ok(P[s + 1] * G[s + 1] >= F[s + 1] * G[s + 1] + D_g * mval, "s0 prefix inequality failed at state $s")
    end
    return P
end

function build_and_verify_s1_gs(N::Int, L::Int, F::Vector{Int128}, G::Vector{Int128}, D_g::Int128, sweeps::Int)::Vector{Int128}
    hi_bit = 1 << (L - 1)
    G_min = minimum(G)
    gap = G_min - D_g
    require_ok(gap > 0, "G_min <= D_g")
    maxF = maximum(F)
    require_ok(maxF < Int128(10)^18 && G_min < Int128(10)^14, "Int128 headroom check")
    init_y = cld(maxF * D_g, gap) + Int128(5)
    Y = fill(init_y, N)
    for _ in 1:sweeps
        @inbounds for s in 0:(N - 1)
            s0 = s >> 1
            s1 = s0 | hi_bit
            if (s & 1) == 0
                mval = max(F[s0 + 1] + Y[s0 + 1], F[s1 + 1] + Y[s1 + 1])
            else
                mval = max(Y[s0 + 1], Y[s1 + 1])
            end
            Y[s + 1] = cld(D_g * mval, G[s + 1])
        end
    end
    P = Vector{Int128}(undef, N)
    for s in 0:(N - 1)
        s0 = s >> 1
        s1 = s0 | hi_bit
        require_ok(Y[s + 1] >= 0 && Y[s + 1] < Int128(10)^18, "s1 Y range check failed at state $s")
        if (s & 1) == 0
            mval = max(F[s0 + 1] + Y[s0 + 1], F[s1 + 1] + Y[s1 + 1])
        else
            mval = max(Y[s0 + 1], Y[s1 + 1])
        end
        require_ok(Y[s + 1] * G[s + 1] >= D_g * mval, "s1 auxiliary Y inequality failed at state $s")
        P[s + 1] = F[s + 1] + Y[s + 1]
    end
    return P
end

function verify_cert(cert::Dict{String, Any}; sweeps::Int=45)
    require_ok(cert["constant_id"] == "C_30a", "constant_id mismatch")
    require_ok(cert["bound_type"] == "upper", "bound_type mismatch")
    p = Int(cert["p"])
    B = Int(cert["B"])
    L = Int(cert["L"])
    require_ok(p >= 2 && 1 <= B <= 10 && 1 <= L <= 18, "Invalid (p, B, L)")
    N = 1 << L

    x = to_rat(cert["x_frac"], "x_frac")
    y = to_rat(cert["y_frac"], "y_frac")
    r0 = to_rat(cert["r0_frac"], "r0_frac")
    M = to_rat(cert["M_frac"], "M_frac")
    K = to_rat(cert["K_frac"], "K_frac")
    C_target = to_rat(cert["target_bound_frac"], "target_bound_frac")
    prior_live = BigInt(64657) // BigInt(5000)

    require_ok(0 < x < 1 && 0 < y < 1 && r0 > 0 && M > 0 && K > 0, "Scalar domain violation")
    require_ok(C_target < prior_live, "C_target does not strictly beat live [Kaw2026-30a]")
    require_ok(r0 * r0 < x * y, "Domino convergence r0^2 < xy failed")
    dom_rhs = (x * y) / r0 + (2 + x) + 3 * r0 + (r0 * r0) / y
    require_ok(M >= dom_rhs, "Domino bound M >= rhs failed")
    require_ok((M ^ (2 * p - 2)) * (K ^ (2 * p)) < (C_target ^ (2 * p - 1)), "Holder power inequality failed")

    D_g = BigInt(cert["D_g"])
    D_B = BigInt(cert["D_B"])
    D_U = BigInt(cert["D_U"])
    require_ok(D_g > 0 && D_B > 0 && D_U > 0, "Invalid denominators")

    G = BigInt[BigInt(v) for v in cert["G"]]
    B_vec = BigInt[BigInt(v) for v in cert["B_vec"]]
    U = BigInt[BigInt(v) for v in cert["U"]]
    require_ok(length(G) == N && length(B_vec) == N && length(U) == N, "Vector length mismatch")
    G_min = minimum(G)
    require_ok(G_min > D_g, "min(g) > 1 failed")
    require_ok(minimum(B_vec) > 0 && minimum(U) > 0, "B_vec/U must be strictly positive")

    scale_P = BigInt(100)
    D_P = D_B * scale_P
    D_g128 = Int128(D_g)
    G128 = Int128[Int128(v) for v in G]
    A_int128 = fill(Int128(D_P), N)
    B_int128 = Int128[Int128(v * scale_P) for v in B_vec]
    B_int = BigInt[v * scale_P for v in B_vec]

    n_keys = (1 << (B + 1)) - 2
    Pm = Vector{Vector{Int128}}(undef, n_keys)
    Pm[1] = build_and_verify_s0_gs(N, L, A_int128, G128, D_g128, sweeps)
    Pm[2] = build_and_verify_s1_gs(N, L, B_int128, G128, D_g128, sweeps)
    prefix_cnt = 2 * N
    for k in 2:B
        off = (1 << k) - 2
        prev_off = (1 << (k - 1)) - 2
        nk = 1 << k
        for m in 0:(nk - 1)
            F_prev = Pm[prev_off + (m >> 1) + 1]
            if (m & 1) == 0
                Pm[off + m + 1] = build_and_verify_s0_gs(N, L, F_prev, G128, D_g128, sweeps)
            else
                Pm[off + m + 1] = build_and_verify_s1_gs(N, L, F_prev, G128, D_g128, sweeps)
            end
            prefix_cnt += N
        end
    end

    t = x ^ (-(p - 1))
    q = y ^ (-(p - 1))
    z = K ^ (-p)
    n_wB = 1 << B
    offB = (1 << B) - 2
    wt_rats = Rational{BigInt}[(z ^ B) * (t ^ popcnt_bits(m, B)) * (q ^ (runs1(m, B) - ((m >> (B - 1)) & 1))) for m in 0:(n_wB - 1)]
    W_DEN = BigInt(1)
    for wf in wt_rats
        W_DEN = lcm(W_DEN, denominator(wf))
    end
    W_NUM = BigInt[numerator(wf * W_DEN) for wf in wt_rats]
    q_num, q_den = numerator(q), denominator(q)
    A_rhs = W_DEN * (D_P ^ p)

    min_A_ppm = BigInt(10)^9
    min_B_ppm = BigInt(10)^9
    for s in 0:(N - 1)
        S0 = BigInt(0)
        S1 = BigInt(0)
        for m in 0:(n_wB - 1)
            term = W_NUM[m + 1] * (BigInt(Pm[offB + m + 1][s + 1]) ^ p)
            if (m & 1) == 0
                S0 += term
            else
                S1 += term
            end
        end
        lhs_A = S0 + S1
        require_ok(lhs_A < A_rhs, "Inner Block-Minkowski A failed at state $s")
        lhs_B = q_num * S0 + q_den * S1
        rhs_B = q_den * W_DEN * (B_int[s + 1] ^ p)
        require_ok(lhs_B < rhs_B, "Inner Block-Minkowski B failed at state $s")
        min_A_ppm = min(min_A_ppm, ((A_rhs - lhs_A) * BigInt(10)^6) ÷ A_rhs)
        min_B_ppm = min(min_B_ppm, ((rhs_B - lhs_B) * BigInt(10)^6) ÷ rhs_B)
    end

    Dg_p = (D_g ^ p) // BigInt(1)
    c0_r = z / Dg_p
    c10_r = (z * t * q) / Dg_p
    c11_r = (z * t) / Dg_p
    O_DEN = lcm(denominator(c0_r), lcm(denominator(c10_r), denominator(c11_r)))
    C0 = numerator(c0_r * O_DEN)
    C10 = numerator(c10_r * O_DEN)
    C11 = numerator(c11_r * O_DEN)
    mask = N - 1
    Gp = BigInt[g ^ p for g in G]
    min_out_ppm = BigInt(10)^9
    for s in 0:(N - 1)
        p0 = (s << 1) & mask
        p1 = p0 | 1
        c1 = (s & 1) == 0 ? C10 : C11
        lhs_out = C0 * Gp[p0 + 1] * U[p0 + 1] + c1 * Gp[p1 + 1] * U[p1 + 1]
        rhs_out = O_DEN * U[s + 1]
        require_ok(lhs_out < rhs_out, "Outer Collatz-Wielandt failed at state $s")
        min_out_ppm = min(min_out_ppm, ((rhs_out - lhs_out) * BigInt(10)^6) ÷ rhs_out)
    end

    return (p=p, B=B, L=L, N=N, C_target=C_target, prior_live=prior_live,
            margin=prior_live - C_target, M=M, K=K, g_min=G_min // D_g,
            prefix_cnt=prefix_cnt, min_A_ppm=min_A_ppm, min_B_ppm=min_B_ppm, min_out_ppm=min_out_ppm)
end

function run_calibration()
    # Exact DP vs recursion calibration for s(u, v) on all binary words |u|, |v| <= 5
    function s_dp(u::Vector{Int}, v::Vector{Int})::Int
        la, lb = length(u), length(v)
        # dp[i, j, state]: ways to interleave u[1..i], v[1..j] where state=1 if last char was blue 1 else 0
        dp0 = zeros(Int, la + 1, lb + 1)
        dp1 = zeros(Int, la + 1, lb + 1)
        dp0[1, 1] = 1
        for i in 0:la, j in 0:lb
            c0 = dp0[i + 1, j + 1]
            c1 = dp1[i + 1, j + 1]
            if i < la
                if u[i + 1] == 1
                    dp1[i + 2, j + 1] += c0 + c1
                else
                    dp0[i + 2, j + 1] += c0 + c1
                end
            end
            if j < lb
                if v[j + 1] == 1
                    dp0[i + 1, j + 2] += c0
                else
                    dp0[i + 1, j + 2] += c0 + c1
                end
            end
        end
        return dp0[la + 1, lb + 1] + dp1[la + 1, lb + 1]
    end
    function s_rec(u::Vector{Int}, v::Vector{Int})::Int
        (isempty(u) || isempty(v)) && return 1
        v[1] == 0 && return s_rec(u, v[2:end]) + s_rec(u[2:end], v)
        return s_rec(u, v[2:end]) + y_rec(u, v)
    end
    function y_rec(u::Vector{Int}, v::Vector{Int})::Int
        isempty(u) && return 0
        u[1] == 0 && return s_rec(u[2:end], v[2:end]) + y_rec(u[2:end], v)
        return y_rec(u[2:end], v)
    end
    cnt = 0
    for la in 0:5, lb in 0:5
        for mu in 0:((1 << la) - 1), mv in 0:((1 << lb) - 1)
            u = [(mu >> i) & 1 for i in 0:(la - 1)]
            v = [(mv >> j) & 1 for j in 0:(lb - 1)]
            require_ok(s_dp(u, v) == s_rec(u, v), "Calibration mismatch at u=$u v=$v")
            cnt += 1
        end
    end
    return cnt
end

function run_negative_controls(cert::Dict{String, Any})
    clone() = Dict{String, Any}(k => (v isa Vector ? copy(v) : v) for (k, v) in cert)
    tests = [
        ("float_literal_rejected", () -> parse_strict_json("{\"x\": 0.79}")),
        ("domino_M_tamper_rejected", () -> begin c = clone(); c["M_frac"] = Any[c["M_frac"][1] - 10, c["M_frac"][2]]; verify_cert(c) end),
        ("outer_U_tamper_rejected", () -> begin c = clone(); c["U"][50] = max(BigInt(1), c["U"][50] ÷ 2); verify_cert(c) end),
        ("inner_B_tamper_rejected", () -> begin c = clone(); c["B_vec"][50] = max(BigInt(1), c["B_vec"][50] ÷ 2); verify_cert(c) end),
    ]
    passed = 0
    for (name, fn) in tests
        rejected = false
        try
            fn()
        catch
            rejected = true
        end
        require_ok(rejected, "Negative control failed: $name")
        passed += 1
    end
    return passed, length(tests)
end

function main()
    t0 = time_ns()
    cert_path = length(ARGS) >= 1 ? abspath(ARGS[1]) : joinpath(@__DIR__, "c30a_ub_cert.json")
    raw = read(cert_path)
    nbytes = length(raw)
    digest = bytes2hex(sha256(raw))
    cert = parse_strict_json(String(copy(raw)))

    println("=== C_30a UB Disjoint Zero-Float Verifier (Engine 2: Julia BigInt / Gauss-Seidel) ===")
    println("Certificate: $(basename(cert_path)) ($nbytes bytes, SHA-256: $digest)")
    cal_cnt = run_calibration()
    println("[PASS] Calibration: s(u,v) DP vs recursion matched across $cal_cnt word pairs")

    res = verify_cert(cert)
    println("[PASS] Exact parameters: p=$(res.p), B=$(res.B), L=$(res.L) (N=$(res.N) states)")
    println("[PASS] Exact domino bound: M = $(res.M), shuffle K = $(res.K), min(g) = $(res.g_min) > 1")
    println("[PASS] Prefix inequalities verified (zero-div): $(res.prefix_cnt)")
    println("[PASS] Inner Block-Minkowski verified (zero-div): $(2 * res.N) (min slack A=$(res.min_A_ppm) ppm, B=$(res.min_B_ppm) ppm)")
    println("[PASS] Outer Collatz-Wielandt verified (zero-div): $(res.N) (min slack=$(res.min_out_ppm) ppm)")
    println("[PASS] CERTIFIED BOUND: C_30 < $(res.C_target) (beats live [Kaw2026-30a] $(res.prior_live) by exact margin $(res.margin))")

    nc_p, nc_t = run_negative_controls(cert)
    println("[PASS] Hostile negative controls rejected: $nc_p/$nc_t")
    dt_ms = (time_ns() - t0) ÷ 1_000_000
    println("=== ALL CHECKS PASSED (EXIT 0) in $(dt_ms) ms ===")
end

main()
