#!/usr/bin/env julia
#=
Engine 2 Independent Zero-Float Pure-Stdlib Verifier for C_38a Lower Bound
(Square-Lattice Self-Avoiding Walk Connective Constant mu_{Z^2}).

Zero external packages, zero using/import, zero Float16/Float32/Float64,
zero BigFloat/setrounding, zero @assert, zero hardcoded OS paths.
Uses ONLY Julia Core/Base BigInt and Rational{BigInt}.

Verifies mu_{Z^2} > 2^64 / 7005158900000000000 = 2.633308442684... strictly
beating live teorth/optimizationproblems SOTA [Tir2026-38a]
2^64 / 7005160740000000000 = 2.6333077510... by > +6.916e-7.
=#

const SCALE_BITS = 56
const SCALE = BigInt(1) << SCALE_BITS
const FUG_BITS = 64
const FUG_DEN = BigInt(1) << FUG_BITS
const POW_BITS = 96
const POW_UNIT = BigInt(1) << POW_BITS
const LIVE_SOTA_Q = BigInt(7005160740000000000)
const LIVE_SOTA = FUG_DEN // LIVE_SOTA_Q
const MAX_INT_BITS = 256
# Hardcoded canonical SHA-256 pins for immutable MIT upstream strip/kernel tables (DEF-THETA-C38A-01)
const PIN_Q0_MIT_BASE = BigInt(7005181359400581633)
const PIN_Q1_MIT_FRESH = BigInt(7005159000000000000)
const PIN_MIT_BASE_TABLES_SHA256 = "91f06df5e4a51f468509a90c7935de303cc1ab549a959c51469665a3d1ce6d94"
const PIN_MIT_FRESH_TABLES_SHA256 = "be316d0ba7ad62aa8915145f77f624c3a4923e3557e8e182cec15f092d519b21"

# Pure-Base FIPS 180-4 streaming SHA-256 (zero using/import, zero floats)
const SHA256_K = (
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
)

mutable struct Sha256Ctx
    h::Vector{UInt32}
    buf::Vector{UInt8}
    buflen::Int
    total_bytes::UInt64
    w::Vector{UInt32}
end

function Sha256Ctx()
    return Sha256Ctx(
        UInt32[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19],
        zeros(UInt8, 64), 0, UInt64(0), zeros(UInt32, 64),
    )
end

@inline rotr32(x::UInt32, n::Int)::UInt32 = (x >> n) | (x << (32 - n))

function sha256_compress!(ctx::Sha256Ctx)
    b = ctx.buf; w = ctx.w
    for i in 1:16
        j = 4 * (i - 1)
        w[i] = (UInt32(b[j + 1]) << 24) | (UInt32(b[j + 2]) << 16) | (UInt32(b[j + 3]) << 8) | UInt32(b[j + 4])
    end
    for i in 17:64
        s0 = rotr32(w[i - 15], 7) ⊻ rotr32(w[i - 15], 18) ⊻ (w[i - 15] >> 3)
        s1 = rotr32(w[i - 2], 17) ⊻ rotr32(w[i - 2], 19) ⊻ (w[i - 2] >> 10)
        w[i] = w[i - 16] + s0 + w[i - 7] + s1
    end
    h = ctx.h
    a, b0, c, d, e, f, g, h0 = h[1], h[2], h[3], h[4], h[5], h[6], h[7], h[8]
    for i in 1:64
        S1 = rotr32(e, 6) ⊻ rotr32(e, 11) ⊻ rotr32(e, 25)
        ch = (e & f) ⊻ ((~e) & g)
        t1 = h0 + S1 + ch + SHA256_K[i] + w[i]
        S0 = rotr32(a, 2) ⊻ rotr32(a, 13) ⊻ rotr32(a, 22)
        maj = (a & b0) ⊻ (a & c) ⊻ (b0 & c)
        t2 = S0 + maj
        h0 = g; g = f; f = e; e = d + t1
        d = c; c = b0; b0 = a; a = t1 + t2
    end
    h[1] += a; h[2] += b0; h[3] += c; h[4] += d
    h[5] += e; h[6] += f;  h[7] += g; h[8] += h0
    return nothing
end

function sha256_update_str!(ctx::Sha256Ctx, s::String)
    for byte in codeunits(s)
        ctx.buflen += 1
        ctx.buf[ctx.buflen] = byte
        ctx.total_bytes += UInt64(1)
        if ctx.buflen == 64
            sha256_compress!(ctx)
            ctx.buflen = 0
        end
    end
    return nothing
end

function sha256_update_vec!(ctx::Sha256Ctx, prefix::String, vec::Vector{BigInt})
    sha256_update_str!(ctx, prefix)
    for (idx, x) in enumerate(vec)
        if idx > 1
            sha256_update_str!(ctx, ",")
        end
        sha256_update_str!(ctx, string(x))
    end
    sha256_update_str!(ctx, "\n")
    return nothing
end

function sha256_hexdigest!(ctx::Sha256Ctx)::String
    bit_len = ctx.total_bytes << 3
    ctx.buflen += 1
    ctx.buf[ctx.buflen] = UInt8(0x80)
    if ctx.buflen > 56
        while ctx.buflen < 64
            ctx.buflen += 1; ctx.buf[ctx.buflen] = UInt8(0x00)
        end
        sha256_compress!(ctx)
        ctx.buflen = 0
    end
    while ctx.buflen < 56
        ctx.buflen += 1; ctx.buf[ctx.buflen] = UInt8(0x00)
    end
    for k in 0:7
        ctx.buf[57 + k] = UInt8((bit_len >> (56 - 8 * k)) & 0xff)
    end
    sha256_compress!(ctx)
    ctx.buflen = 0
    hex_chars = "0123456789abcdef"
    out = Vector{UInt8}(undef, 64)
    pos = 1
    for hv in ctx.h
        for sh in 28:-4:0
            out[pos] = codeunit(hex_chars, Int((hv >> sh) & 0x0f) + 1)
            pos += 1
        end
    end
    return String(out)
end

struct CertRejectError <: Exception
    msg::String
end

@inline function req(cond::Bool, msg::String)
    cond || throw(CertRejectError(msg))
    return nothing
end

# ---------------------------------------------------------------------------
# Strict Zero-Float, Zero-Duplicate-Key Recursive-Descent JSON Parser
# ---------------------------------------------------------------------------
mutable struct JsonScanner
    s::String
    pos::Int
    len::Int
end

function skip_ws!(sc::JsonScanner)
    while sc.pos <= sc.len
        c = sc.s[sc.pos]
        if c == ' ' || c == '\t' || c == '\r' || c == '\n'
            sc.pos = nextind(sc.s, sc.pos)
        else
            break
        end
    end
end

function parse_json_string!(sc::JsonScanner)::String
    req(sc.pos <= sc.len && sc.s[sc.pos] == '"', "expected string quote")
    sc.pos = nextind(sc.s, sc.pos)
    buf = IOBuffer()
    while sc.pos <= sc.len
        c = sc.s[sc.pos]
        if c == '"'
            sc.pos = nextind(sc.s, sc.pos)
            return String(take!(buf))
        elseif c == '\\'
            sc.pos = nextind(sc.s, sc.pos)
            req(sc.pos <= sc.len, "unterminated escape in JSON string")
            esc = sc.s[sc.pos]
            sc.pos = nextind(sc.s, sc.pos)
            if esc == '"' || esc == '\\' || esc == '/'
                write(buf, esc)
            elseif esc == 'b'
                write(buf, '\b')
            elseif esc == 'f'
                write(buf, '\f')
            elseif esc == 'n'
                write(buf, '\n')
            elseif esc == 'r'
                write(buf, '\r')
            elseif esc == 't'
                write(buf, '\t')
            elseif esc == 'u'
                hex_chars = UInt8[]
                for _ in 1:4
                    req(sc.pos <= sc.len, "short \\u escape")
                    h = sc.s[sc.pos]
                    req(isascii(h), "non-ASCII in \\u escape")
                    push!(hex_chars, UInt8(h))
                    sc.pos = nextind(sc.s, sc.pos)
                end
                hex_str = String(hex_chars)
                parsed = tryparse(UInt32, hex_str; base=16)
                req(parsed !== nothing, "invalid hex in \\u escape: " * hex_str)
                code = parsed::UInt32
                req(!(UInt32(0xD800) <= code <= UInt32(0xDFFF)), "lone UTF-16 surrogate in \\u escape")
                write(buf, Char(code))
            else
                throw(CertRejectError("invalid escape char in JSON string"))
            end
        else
            req(UInt32(c) >= UInt32(0x20), "unescaped control char in JSON string")
            write(buf, c)
            sc.pos = nextind(sc.s, sc.pos)
        end
    end
    throw(CertRejectError("unterminated JSON string"))
end

function parse_json_int!(sc::JsonScanner)::BigInt
    start_pos = sc.pos
    if sc.pos <= sc.len && sc.s[sc.pos] == '-'
        sc.pos = nextind(sc.s, sc.pos)
    end
    digit_start = sc.pos
    req(sc.pos <= sc.len && '0' <= sc.s[sc.pos] <= '9', "expected digit in JSON integer")
    if sc.s[sc.pos] == '0'
        sc.pos = nextind(sc.s, sc.pos)
        if sc.pos <= sc.len && '0' <= sc.s[sc.pos] <= '9'
            throw(CertRejectError("leading zero in JSON number"))
        end
    else
        while sc.pos <= sc.len && '0' <= sc.s[sc.pos] <= '9'
            sc.pos = nextind(sc.s, sc.pos)
        end
    end
    if sc.pos <= sc.len
        nxt = sc.s[sc.pos]
        if nxt == '.' || nxt == 'e' || nxt == 'E'
            throw(CertRejectError("JSON float/scientific literal forbidden"))
        end
    end
    tok = sc.s[start_pos:prevind(sc.s, sc.pos)]
    req(!isempty(tok) && digit_start <= prevind(sc.s, sc.pos), "empty integer token")
    v = tryparse(BigInt, tok)
    req(v !== nothing, "invalid BigInt token")
    return v::BigInt
end

function match_literal!(sc::JsonScanner, lit::String)::Bool
    p = sc.pos
    for ch in lit
        if p > sc.len || sc.s[p] != ch
            return false
        end
        p = nextind(sc.s, p)
    end
    sc.pos = p
    return true
end

function parse_json_value!(sc::JsonScanner)::Any
    skip_ws!(sc)
    req(sc.pos <= sc.len, "unexpected EOF in JSON")
    c = sc.s[sc.pos]
    if c == '{'
        sc.pos = nextind(sc.s, sc.pos)
        obj = Dict{String, Any}()
        skip_ws!(sc)
        if sc.pos <= sc.len && sc.s[sc.pos] == '}'
            sc.pos = nextind(sc.s, sc.pos)
            return obj
        end
        while true
            skip_ws!(sc)
            k = parse_json_string!(sc)
            req(!haskey(obj, k), "Duplicate JSON key forbidden: " * k)
            skip_ws!(sc)
            req(sc.pos <= sc.len && sc.s[sc.pos] == ':', "expected ':' in JSON object")
            sc.pos = nextind(sc.s, sc.pos)
            obj[k] = parse_json_value!(sc)
            skip_ws!(sc)
            req(sc.pos <= sc.len, "unterminated JSON object")
            sep = sc.s[sc.pos]
            if sep == '}'
                sc.pos = nextind(sc.s, sc.pos)
                return obj
            elseif sep == ','
                sc.pos = nextind(sc.s, sc.pos)
            else
                throw(CertRejectError("expected ',' or '}' in JSON object"))
            end
        end
    elseif c == '['
        sc.pos = nextind(sc.s, sc.pos)
        arr = Any[]
        skip_ws!(sc)
        if sc.pos <= sc.len && sc.s[sc.pos] == ']'
            sc.pos = nextind(sc.s, sc.pos)
            return arr
        end
        while true
            push!(arr, parse_json_value!(sc))
            skip_ws!(sc)
            req(sc.pos <= sc.len, "unterminated JSON array")
            sep = sc.s[sc.pos]
            if sep == ']'
                sc.pos = nextind(sc.s, sc.pos)
                return arr
            elseif sep == ','
                sc.pos = nextind(sc.s, sc.pos)
            else
                throw(CertRejectError("expected ',' or ']' in JSON array"))
            end
        end
    elseif c == '"'
        return parse_json_string!(sc)
    elseif c == '-' || ('0' <= c <= '9')
        return parse_json_int!(sc)
    elseif match_literal!(sc, "true")
        return true
    elseif match_literal!(sc, "false")
        return false
    elseif match_literal!(sc, "null")
        return nothing
    else
        throw(CertRejectError("invalid JSON token (possibly NaN/Infinity)"))
    end
end

function parse_strict_json(raw::String)::Dict{String, Any}
    sc = JsonScanner(raw, firstindex(raw), lastindex(raw))
    val = parse_json_value!(sc)
    skip_ws!(sc)
    req(sc.pos > sc.len, "trailing content after JSON document")
    req(val isa Dict{String, Any}, "top-level JSON must be an object")
    return val::Dict{String, Any}
end

# ---------------------------------------------------------------------------
# Strict Integer & Rational Parsers (BigInt everywhere, bit-capped)
# ---------------------------------------------------------------------------
bitlen(n::BigInt) = n == 0 ? 0 : ndigits(abs(n); base=2)

function is_digits_only(s::AbstractString)::Bool
    isempty(s) && return false
    for ch in s
        ('0' <= ch <= '9') || return false
    end
    return true
end

function parse_int_str(val::Any, label::String)::BigInt
    req(val isa String, label * ": must be integer string")
    s = strip(val::String)
    req(!isempty(s), label * ": empty integer string")
    if first(s) == '-'
        rest = SubString(s, nextind(s, firstindex(s)))
        req(is_digits_only(rest), label * ": invalid signed integer")
    else
        req(is_digits_only(s), label * ": invalid unsigned integer")
    end
    v = tryparse(BigInt, s)
    req(v !== nothing, label * ": BigInt parse failed")
    bv = v::BigInt
    req(bitlen(bv) <= MAX_INT_BITS, label * ": bit length exceeded")
    return bv
end

function parse_exact_int(val::Any, label::String)::BigInt
    req(val isa BigInt, label * ": must be JSON integer")
    bv = val::BigInt
    req(bitlen(bv) <= MAX_INT_BITS, label * ": bit length exceeded")
    return bv
end

function parse_exact_rat(val::Any, label::String)::Rational{BigInt}
    req(val isa String, label * ": must be rational string")
    s = strip(val::String)
    req(!isempty(s), label * ": empty string")
    for ch in s
        if ch == '.' || ch == 'e' || ch == 'E' || ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == '+'
            throw(CertRejectError(label * ": forbidden char in rational"))
        end
    end
    parts = split(s, '/')
    if length(parts) == 2
        num = parse_int_str(String(parts[1]), label * ".num")
        den = parse_int_str(String(parts[2]), label * ".den")
        req(den > 0, label * ": denominator <= 0")
        return num // den
    elseif length(parts) == 1
        return parse_int_str(String(parts[1]), label) // BigInt(1)
    else
        throw(CertRejectError(label * ": malformed fraction"))
    end
end

function parse_vec_str(raw::Any, N::Int, label::String; strict_pos::Bool=false)::Vector{BigInt}
    req(raw isa Vector && length(raw) == N, label * ": bad vector length")
    out = Vector{BigInt}(undef, N)
    for i in 1:N
        v = parse_int_str(raw[i], label)
        if strict_pos
            req(v > 0, label * ": entry <= 0")
        else
            req(v >= 0, label * ": entry < 0")
        end
        out[i] = v
    end
    return out
end

# ---------------------------------------------------------------------------
# Exact Integer Arithmetic & Monotone Directed-Power Transport
# ---------------------------------------------------------------------------
strip_cap(w::Int, g::Int) = 80 * w * w + (241 + g) * w + 8
kernel_cap(d::Int, G::Int) = 120 * d * d + (496 + 8 * G) * d + 12

function pow_down(q_num::BigInt, q_den::BigInt, exp::Int)::BigInt
    req(q_num > 0 && q_num <= q_den && exp >= 0, "pow_down: invalid domain")
    (q_num == q_den || exp == 0) && return POW_UNIT
    x = fld(q_num * POW_UNIT, q_den)
    y = POW_UNIT
    e = exp
    while e > 0
        if isodd(e)
            y = fld(y * x, POW_UNIT)
        end
        x = fld(x * x, POW_UNIT)
        e >>= 1
    end
    return y
end

@inline mul_q_lo(a::BigInt, q::BigInt) = (a * q) >> FUG_BITS
@inline mul_S_lo(a::BigInt, b::BigInt) = (a * b) >> SCALE_BITS

function pair_dot_lo(G::Int, u::Vector{BigInt}, v::Vector{BigInt})::BigInt
    acc = BigInt(0)
    for a in 0:(G - 1)
        ag = a * G
        for b in 0:(G - 1)
            acc += u[ag + b + 1] * v[b * G + a + 1]
        end
    end
    return (BigInt(2) * acc) >> SCALE_BITS
end

function pair_Q(G::Int, u::Vector{BigInt}, v::Vector{BigInt})::Rational{BigInt}
    acc = BigInt(0)
    for a in 0:(G - 1)
        ag = a * G
        for b in 0:(G - 1)
            acc += u[ag + b + 1] * v[b * G + a + 1]
        end
    end
    return (BigInt(2) * acc) // (SCALE * SCALE)
end

function compute_analytic_w1_exact(G::Int, q::BigInt)
    D = FUG_DEN
    num_B = SCALE * q * (D + q)
    den_B = D * (D - q)
    B1_lo = fld(num_B, den_B)
    B1_hi = cld(num_B, den_B)
    max_p = 2 * G + 3
    qp = Vector{BigInt}(undef, max_p)
    dp = Vector{BigInt}(undef, max_p)
    qp[1] = BigInt(1)
    dp[1] = BigInt(1)
    for k in 2:max_p
        qp[k] = qp[k - 1] * q
        dp[k] = dp[k - 1] * D
    end
    N = G * G
    C1_lo = Vector{BigInt}(undef, N)
    C1_hi = Vector{BigInt}(undef, N)
    for a in 1:G
        factor_a = dp[a + 1] + q * dp[a] - qp[a + 1]
        for b in 1:G
            num_c = SCALE * qp[b + 3] * factor_a
            den_c = dp[a + b + 2] * (D - q)
            idx = (a - 1) * G + b
            C1_lo[idx] = fld(num_c, den_c)
            C1_hi[idx] = cld(num_c, den_c)
        end
    end
    return B1_lo, B1_hi, C1_lo, C1_hi
end

function check_analytic_w1(G::Int, q::BigInt, B1_lo::BigInt, B1_hi::BigInt,
                           C1_lo::Vector{BigInt}, C1_hi::Vector{BigInt})::Int
    D = FUG_DEN
    num_B = SCALE * q * (D + q)
    den_B = D * (D - q)
    req(B1_lo <= B1_hi, "Analytic w=1: B1_lo > B1_hi")
    req(B1_lo * den_B <= num_B, "Analytic w=1: B1_lo > exact B_1(x)")
    req(B1_hi * den_B >= num_B, "Analytic w=1: B1_hi < exact B_1(x)")

    max_p = 2 * G + 3
    qp = Vector{BigInt}(undef, max_p)
    dp = Vector{BigInt}(undef, max_p)
    qp[1] = BigInt(1)
    dp[1] = BigInt(1)
    for k in 2:max_p
        qp[k] = qp[k - 1] * q
        dp[k] = dp[k - 1] * D
    end

    for a in 1:G
        factor_a = dp[a + 1] + q * dp[a] - qp[a + 1]
        for b in 1:G
            num_c = SCALE * qp[b + 3] * factor_a
            den_c = dp[a + b + 2] * (D - q)
            idx = (a - 1) * G + b
            req(C1_lo[idx] <= C1_hi[idx], "Analytic w=1: C1_lo > C1_hi")
            req(C1_lo[idx] * den_c <= num_c, "Analytic w=1: C1_lo > exact")
            req(C1_hi[idx] * den_c >= num_c, "Analytic w=1: C1_hi < exact")
        end
    end
    return G * G + 1
end

function check_decoupled_partition_calibration()::Int
    M_B, M_C, s, D = 7, 5, 2, 3
    checked = 0
    for W in 1:11
        for mask in 0:((1 << (W - 1)) - 1)
            checked += 1
            if W <= M_B
                continue
            end
            p0 = 0
            for c in s:M_C
                if c < W && (((mask >> (c - 1)) & 1) == 1)
                    p0 = c
                    break
                end
            end
            p0 == 0 && continue
            seams = Int[p0]
            cur = p0
            ok = true
            while W - cur > M_C
                nxt = 0
                lim = (cur + D < W) ? (cur + D) : (W - 1)
                for c in (cur + 1):lim
                    if ((mask >> (c - 1)) & 1) == 1
                        nxt = c
                        break
                    end
                end
                if nxt == 0
                    ok = false
                    break
                end
                push!(seams, nxt)
                cur = nxt
            end
            ok || continue
            suf = W - cur
            req(W > M_B, "Partition calibration overlap")
            req(s <= seams[1] <= M_C && 1 <= suf <= M_C, "Partition bad seam/suf")
            if length(seams) == 1
                req(seams[1] + suf > M_B, "Partition single-seam overlap")
            else
                last_step = seams[end] - seams[end - 1]
                req(1 <= last_step <= D && suf > M_C - last_step && W >= M_C + s + 1, "Partition multi-seam violation")
            end
        end
    end
    req(2 + 3 + 3 == 8 && 3 > 5 - 3, "Partition sharpness witness failed")
    return checked
end

# ---------------------------------------------------------------------------
# Parsed Tables Container & Main Verification
# ---------------------------------------------------------------------------
struct ParsedTables
    B1_lo::BigInt
    B1_hi::BigInt
    C1_lo::Vector{BigInt}
    C1_hi::Vector{BigInt}
    U::Vector{BigInt}
    I_fresh::Dict{Int, BigInt}
    I_base::Dict{Int, BigInt}
    F_fresh::Dict{Int, Vector{BigInt}}
    F_base::Dict{Int, Vector{BigInt}}
    V_base::Dict{Int, Vector{BigInt}}
    K_fresh::Dict{Int, Vector{BigInt}}
    K_base::Dict{Int, Vector{BigInt}}
    F_hi::Dict{Int, Vector{BigInt}}
end

function verify_upstream_table_pins(q0::BigInt, q1::BigInt, pt::ParsedTables)
    req(q0 == PIN_Q0_MIT_BASE, "q0_mit_base != pinned MIT base fugacity")
    req(q1 == PIN_Q1_MIT_FRESH, "q1_mit_fresh != pinned MIT fresh fugacity")
    hb = Sha256Ctx()
    sha256_update_str!(hb, "C38A_BASE_V1\nq0=" * string(q0) * "\n")
    for w in 16:19
        sha256_update_str!(hb, "Ib[" * string(w) * "]=" * string(pt.I_base[w]) * "\n")
    end
    for w in 16:18
        sha256_update_vec!(hb, "Fb[" * string(w) * "]=", pt.F_base[w])
    end
    for w in 4:18
        sha256_update_vec!(hb, "Vb[" * string(w) * "]=", pt.V_base[w])
    end
    for d in 11:14
        sha256_update_vec!(hb, "Kb[" * string(d) * "]=", pt.K_base[d])
    end
    for w in 2:17
        sha256_update_vec!(hb, "Fh[" * string(w) * "]=", pt.F_hi[w])
    end
    got_b = sha256_hexdigest!(hb)
    req(got_b == PIN_MIT_BASE_TABLES_SHA256, "Base MIT table SHA-256 pin mismatch: got " * got_b)

    hf = Sha256Ctx()
    sha256_update_str!(hf, "C38A_FRESH_V1\nq1=" * string(q1) * "\n")
    for w in 2:15
        sha256_update_str!(hf, "If[" * string(w) * "]=" * string(pt.I_fresh[w]) * "\n")
    end
    for w in 2:15
        sha256_update_vec!(hf, "Ff[" * string(w) * "]=", pt.F_fresh[w])
    end
    for d in 1:10
        sha256_update_vec!(hf, "Kf[" * string(d) * "]=", pt.K_fresh[d])
    end
    got_f = sha256_hexdigest!(hf)
    req(got_f == PIN_MIT_FRESH_TABLES_SHA256, "Fresh MIT strip/kernel table SHA-256 pin mismatch: got " * got_f)
    return nothing
end

function verify_cert_dict(cert::Dict{String, Any}, pt_in::Union{ParsedTables, Nothing}=nothing)
    for k in ("schema", "claimed_bound_exact", "parameters", "w1_analytic", "U",
              "I_fresh", "I_base", "F_fresh", "F_base", "V_base", "K_fresh", "K_base", "F_hi")
        req(haskey(cert, k), "Missing required key: " * k)
    end
    req(cert["schema"] == "teorth_c38a_lb_mit_seam_h1_v1", "Unexpected schema")

    params = cert["parameters"]
    req(params isa Dict{String, Any}, "parameters must be object")
    for pk in ("G", "M_B", "M_C", "s", "D", "scale_bits", "fugacity_bits", "pow_bits",
               "q0_mit_base", "q1_mit_fresh", "q_cert", "f_cert",
               "r_num", "r_den", "k_stage", "lam_num", "lam_den")
        req(haskey(params, pk), "parameters missing: " * pk)
    end

    G_big = parse_exact_int(params["G"], "G")
    MB_big = parse_exact_int(params["M_B"], "M_B")
    MC_big = parse_exact_int(params["M_C"], "M_C")
    s_big = parse_exact_int(params["s"], "s")
    D_big = parse_exact_int(params["D"], "D")
    req(G_big == 64 && MB_big == 19 && MC_big == 18 && s_big == 4 && D_big == 14, "Unsupported renewal geometry")
    G, M_B, M_C, s_par, D_par = 64, 19, 18, 4, 14
    req(M_C - s_par == D_par && M_C <= M_B <= M_C + s_par, "Decoupled horizon precondition violated")
    req(parse_exact_int(params["scale_bits"], "scale_bits") == SCALE_BITS, "scale_bits != 56")
    req(parse_exact_int(params["fugacity_bits"], "fugacity_bits") == FUG_BITS, "fugacity_bits != 64")
    req(parse_exact_int(params["pow_bits"], "pow_bits") == POW_BITS, "pow_bits != 96")

    q0 = parse_int_str(params["q0_mit_base"], "q0_mit_base")
    q1 = parse_int_str(params["q1_mit_fresh"], "q1_mit_fresh")
    q2 = parse_int_str(params["q_cert"], "q_cert")
    req(q2 > 0 && q2 <= q1 && q1 < q0 && q0 < FUG_DEN, "Monotone fugacity ordering violated")

    claimed = parse_exact_rat(cert["claimed_bound_exact"], "claimed_bound_exact")
    req(claimed == FUG_DEN // q2, "claimed_bound_exact != 2^64 / q_cert")
    req(claimed > LIVE_SOTA, "Live SOTA gate failed: claimed <= Tir2026-38a")

    f_cert = parse_int_str(params["f_cert"], "f_cert")
    req(f_cert > 0, "f_cert <= 0")
    r_num = parse_int_str(params["r_num"], "r_num")
    r_den = parse_int_str(params["r_den"], "r_den")
    req(r_num > 0 && r_num < r_den, "Contraction ratio r not in (0, 1)")
    k_big = parse_exact_int(params["k_stage"], "k_stage")
    req(k_big >= 1 && k_big <= 5000, "k_stage out of [1, 5000]")
    k_stage = Int(k_big)
    lam_num = parse_int_str(params["lam_num"], "lam_num")
    lam_den = parse_int_str(params["lam_den"], "lam_den")
    req(lam_num > 0 && lam_den > 0, "lambda <= 0")

    N = G * G
    pt = if pt_in === nothing
        w1a = cert["w1_analytic"]
        req(w1a isa Dict{String, Any}, "w1_analytic must be object")
        for wk in ("B1_lo", "B1_hi", "C1_lo", "C1_hi")
            req(haskey(w1a, wk), "w1_analytic missing " * wk)
        end
        B1_lo = parse_int_str(w1a["B1_lo"], "B1_lo")
        B1_hi = parse_int_str(w1a["B1_hi"], "B1_hi")
        C1_lo = parse_vec_str(w1a["C1_lo"], N, "C1_lo")
        C1_hi = parse_vec_str(w1a["C1_hi"], N, "C1_hi")
        U = parse_vec_str(cert["U"], N, "U"; strict_pos=true)

        function get_sub(key::String)::Dict{String, Any}
            v = cert[key]
            req(v isa Dict{String, Any}, key * " must be object")
            return v::Dict{String, Any}
        end
        function get_entry(d::Dict{String, Any}, k::String, lbl::String)
            req(haskey(d, k), "Missing " * lbl)
            return d[k]
        end

        d_if = get_sub("I_fresh"); d_ib = get_sub("I_base")
        d_ff = get_sub("F_fresh"); d_fb = get_sub("F_base")
        d_vb = get_sub("V_base");  d_kf = get_sub("K_fresh")
        d_kb = get_sub("K_base");  d_fh = get_sub("F_hi")

        I_fresh = Dict{Int, BigInt}()
        for w in 1:15
            v = parse_int_str(get_entry(d_if, string(w), "I_fresh"), "I_fresh")
            req(v >= 0, "Negative I_fresh"); I_fresh[w] = v
        end
        I_base = Dict{Int, BigInt}()
        for w in 16:19
            v = parse_int_str(get_entry(d_ib, string(w), "I_base"), "I_base")
            req(v >= 0, "Negative I_base"); I_base[w] = v
        end
        F_fresh = Dict{Int, Vector{BigInt}}(w => parse_vec_str(get_entry(d_ff, string(w), "F_fresh"), N, "F_fresh") for w in 1:15)
        F_base = Dict{Int, Vector{BigInt}}(w => parse_vec_str(get_entry(d_fb, string(w), "F_base"), N, "F_base") for w in 16:18)
        V_base = Dict{Int, Vector{BigInt}}(w => parse_vec_str(get_entry(d_vb, string(w), "V_base"), N, "V_base") for w in 4:18)
        K_fresh = Dict{Int, Vector{BigInt}}(d => parse_vec_str(get_entry(d_kf, string(d), "K_fresh"), N, "K_fresh") for d in 1:10)
        K_base = Dict{Int, Vector{BigInt}}(d => parse_vec_str(get_entry(d_kb, string(d), "K_base"), N, "K_base") for d in 11:14)
        F_hi = Dict{Int, Vector{BigInt}}(w => parse_vec_str(get_entry(d_fh, string(w), "F_hi"), N, "F_hi") for w in 1:17)
        ParsedTables(B1_lo, B1_hi, C1_lo, C1_hi, U, I_fresh, I_base, F_fresh, F_base, V_base, K_fresh, K_base, F_hi)
    else
        pt_in::ParsedTables
    end

    # 1. Analytic w=1 cross-check at q1 (cert binding) AND directly at q_cert (ZERO finite-degree transport on infinite w=1!)
    w1_checks_q1 = check_analytic_w1(G, q1, pt.B1_lo, pt.B1_hi, pt.C1_lo, pt.C1_hi)
    req(pt.I_fresh[1] == pt.B1_lo, "I_fresh[1] != analytic B1_lo")
    req(pt.F_fresh[1] == pt.C1_lo, "F_fresh[1] != analytic C1_lo")
    req(pt.F_hi[1] == pt.C1_hi, "F_hi[1] != analytic C1_hi")

    B1_q2_lo, B1_q2_hi, C1_q2_lo, C1_q2_hi = compute_analytic_w1_exact(G, q2)
    w1_checks = check_analytic_w1(G, q2, B1_q2_lo, B1_q2_hi, C1_q2_lo, C1_q2_hi)
    req(w1_checks == w1_checks_q1 && B1_q2_lo <= B1_q2_hi && B1_q2_hi <= pt.B1_hi, "Direct w=1 analytic bound at q_cert failed")

    # 2. Exact 96-bit outward-downward directed-power length transport ONLY for finite-degree strips w >= 2 and kernels d >= 1
    c0 = Dict{Int, BigInt}()
    c1 = Dict{Int, BigInt}()
    function sc0(m::BigInt, n::Int)::BigInt
        if !haskey(c0, n); c0[n] = pow_down(q2, q0, n); end
        return fld(m * c0[n], POW_UNIT)
    end
    function sc1(m::BigInt, n::Int)::BigInt
        q2 == q1 && return m
        if !haskey(c1, n); c1[n] = pow_down(q2, q1, n); end
        return fld(m * c1[n], POW_UNIT)
    end

    I_t = Dict{Int, BigInt}(1 => B1_q2_lo)
    for w in 2:19
        I_t[w] = w <= 15 ? sc1(pt.I_fresh[w], strip_cap(w, 0)) : sc0(pt.I_base[w], strip_cap(w, 0))
    end
    F_t = Dict{Int, Vector{BigInt}}(1 => C1_q2_lo)
    for w in 2:18
        src = w <= 15 ? pt.F_fresh[w] : pt.F_base[w]
        vec = Vector{BigInt}(undef, N)
        for t in 0:(N - 1)
            cap = strip_cap(w, 2 + div(t, G) + mod(t, G))
            vec[t + 1] = w <= 15 ? sc1(src[t + 1], cap) : sc0(src[t + 1], cap)
        end
        F_t[w] = vec
    end
    for idx in 1:N
        req(F_t[1][idx] <= C1_q2_hi[idx] && C1_q2_hi[idx] <= pt.F_hi[1][idx], "Analytic w=1 enclosure violation")
    end
    for w in 2:17
        fl = F_t[w]; fh = pt.F_hi[w]
        for idx in 1:N
            req(fl[idx] <= fh[idx], "Enclosure violation F_lo > F_hi")
        end
    end

    # 2b. Unconditional hardcoded SHA-256 provenance pin for MIT base & fresh strip/kernel tables (DEF-THETA-C38A-01)
    verify_upstream_table_pins(q0, q1, pt)

    V_t = Dict{Int, Vector{BigInt}}()
    for w in 4:18
        src = pt.V_base[w]
        vec = Vector{BigInt}(undef, N)
        for t in 0:(N - 1)
            vec[t + 1] = sc0(src[t + 1], strip_cap(w, 2 + div(t, G) + mod(t, G)))
        end
        V_t[w] = vec
    end
    K_t = Dict{Int, Vector{BigInt}}()
    for d in 1:14
        src = d <= 10 ? pt.K_fresh[d] : pt.K_base[d]
        cap = kernel_cap(d, G)
        vec = Vector{BigInt}(undef, N)
        for idx in 1:N
            vec[idx] = d <= 10 ? sc1(src[idx], cap) : sc0(src[idx], cap)
        end
        K_t[d] = vec
    end

    # 3. 4,096 componentwise subsolution & finite-stage contraction inequalities
    v_sum = [BigInt(0) for _ in 1:N]
    for w in 4:18
        vw = V_t[w]
        for i in 1:N; v_sum[i] += vw[i]; end
    end
    ku_sum = [BigInt(0) for _ in 1:N]
    for d in 1:14
        kd = K_t[d]
        for i in 1:N; ku_sum[i] += kd[i]; end
    end
    min_slack = BigInt(-1)
    for i in 1:N
        req(v_sum[i] > 0, "v_sum <= 0")
        slack = SCALE * v_sum[i] - f_cert * (pt.U[i] - ku_sum[i])
        req(slack > 0, "Subsolution inequality failed")
        if min_slack < 0 || slack < min_slack
            min_slack = slack
        end
        req((r_den - r_num) * f_cert * pt.U[i] <= r_den * SCALE * v_sum[i], "Contraction inequality failed")
    end

    rk = (r_num // r_den) ^ k_stage
    one_m_rk = (BigInt(1) // BigInt(1)) - rk
    w_vec = Vector{BigInt}(undef, N)
    for i in 1:N
        prod = one_m_rk * ((f_cert * pt.U[i]) // SCALE)
        w_vec[i] = fld(numerator(prod), denominator(prod))
    end

    # 4. Exact h = 1 non-seam end-and-middle refilling extension
    req(BigInt(2) * (q2 ^ 3) * lam_den >= lam_num * (FUG_DEN ^ 2) * (FUG_DEN - q2), "Sec 4.1(a) failed")
    for a in 1:G
        idx = (a - 1) * G + 1
        req(F_t[2][idx] * lam_den >= lam_num * C1_q2_hi[idx], "Sec 4.1(b) failed")
    end
    num_L = q2 * (FUG_DEN ^ 3) + BigInt(2) * (q2 ^ 2) * (FUG_DEN ^ 2) + BigInt(2) * (q2 ^ 3) * FUG_DEN + BigInt(2) * (q2 ^ 4)
    term1_num = (q2 ^ 2) * (num_L ^ 2) * (FUG_DEN ^ 4)
    D_num = Dict{Tuple{Int, Int}, BigInt}()
    for i in 1:3, j in 1:3
        acc = BigInt(0)
        for vv in -3:(i - 1)
            e_exp = j + 2 + abs(vv)
            acc += (q2 ^ e_exp) * (FUG_DEN ^ (8 - e_exp))
        end
        D_num[(i, j)] = acc
    end
    term2_num = BigInt(0)
    for i in 1:3, j in 1:3
        term2_num += BigInt(2) * D_num[(i, j)] * D_num[(j, i)]
    end
    lhs_c_num = term1_num * (FUG_DEN ^ 2) + term2_num
    req(lhs_c_num * SCALE * lam_den >= lam_num * B1_q2_hi * (FUG_DEN ^ 16), "Sec 4.1(c) failed")

    beta1_S = fld(SCALE * lam_num, lam_den)
    beta2_S = fld(SCALE * lam_num * lam_num, lam_den * lam_den)
    x_pow_lo = Vector{BigInt}(undef, G + 2)
    x_pow_lo[1] = SCALE
    for m in 2:(G + 2)
        x_pow_lo[m] = mul_q_lo(x_pow_lo[m - 1], q2)
    end

    function compute_eta_exact(g_vec::Vector{BigInt})::BigInt
        row_sums = [BigInt(0) for _ in 1:G]
        tot = BigInt(0)
        for a in 2:(G - 1)
            for bp in 1:(G - a)
                qv = mul_S_lo(x_pow_lo[bp + 2], g_vec[(bp - 1) * G + a])
                tot += qv
                for rp in (a - 1):(a + bp)
                    row_sums[rp] += qv
                end
            end
        end
        for rp in 1:G
            req(row_sums[rp] <= g_vec[(rp - 1) * G + 1], "Sec 4.2 row inequality (12) failed")
        end
        return BigInt(2) * tot
    end

    betas = Dict{Int, BigInt}(1 => beta1_S, 2 => beta2_S)
    for k in 3:D_par
        betas[k] = compute_eta_exact(F_t[k])
    end
    g_mid = [BigInt(0) for _ in 1:N]
    for pp in (D_par + 1):M_C
        fp = F_t[pp]
        for idx in 1:N; g_mid[idx] += fp[idx]; end
    end
    beta_star = compute_eta_exact(g_mid)

    pref = Dict{Int, Vector{BigInt}}(s_par => [BigInt(0) for _ in 1:N])
    for m in (s_par + 1):M_C
        prev = pref[m - 1]; fhm = pt.F_hi[m - 1]
        pref[m] = [prev[idx] + fhm[idx] for idx in 1:N]
    end
    function b_ge_lo(m::Int)::Vector{BigInt}
        pf = pref[m]
        return [w_vec[idx] > pf[idx] ? (w_vec[idx] - pf[idx]) : BigInt(0) for idx in 1:N]
    end

    d_end_once = mul_S_lo(betas[1], pair_dot_lo(G, V_t[M_C], F_t[s_par]))
    d_end_double = BigInt(0)
    for k in 1:D_par
        m = s_par + k
        if m <= M_C
            d_end_double += BigInt(2) * mul_S_lo(betas[k], pair_dot_lo(G, V_t[M_C], b_ge_lo(m)))
        end
    end
    d_mid = mul_S_lo(beta_star, pair_dot_lo(G, V_t[M_C], b_ge_lo(M_C)))
    d_ext = d_end_once + d_end_double + d_mid

    # 5. Pure + h=1 combined exact rational renewal mass > 1
    function suf(c_start::Int)::Vector{BigInt}
        out = [BigInt(0) for _ in 1:N]
        for j in c_start:M_C
            fj = F_t[j]
            for idx in 1:N; out[idx] += fj[idx]; end
        end
        return out
    end
    i_sum = BigInt(0)
    for w in 1:M_B; i_sum += I_t[w]; end
    m_mass = i_sum // SCALE
    for i_w in s_par:M_C
        m_mass += pair_Q(G, V_t[i_w], suf(M_B + 1 - i_w))
    end
    z_mass = BigInt(0) // BigInt(1)
    for d in 1:D_par
        z_mass += pair_Q(G, K_t[d], suf(M_C + 1 - d))
    end
    pure_mass = m_mass + one_m_rk * (f_cert // SCALE) * z_mass
    total_mass = pure_mass + (d_ext // SCALE)
    req(total_mass > (BigInt(1) // BigInt(1)), "Renewal total mass <= 1")

    return (q_cert=q2, claimed=claimed, w1_checks=w1_checks, min_slack=min_slack,
            d_ext=d_ext, pure_mass=pure_mass, total_mass=total_mass, pt=pt)
end

function rat_to_dec(r::Rational{BigInt}, digits::Int)::String
    sc = BigInt(10) ^ digits
    v = fld(numerator(r) * sc, denominator(r))
    s = string(v)
    if length(s) <= digits
        s = repeat("0", digits - length(s) + 1) * s
    end
    return s[1:(length(s) - digits)] * "." * s[(length(s) - digits + 1):end]
end

fmt_rat(r::Rational{BigInt}) = denominator(r) == 1 ? string(numerator(r)) : string(numerator(r)) * "/" * string(denominator(r))

# ---------------------------------------------------------------------------
# 14 Built-In Adversarial Negative Controls
# ---------------------------------------------------------------------------
function run_negative_controls(base_cert::Dict{String, Any}, pt::ParsedTables)::Int
    passed = 0
    function expect_reject(name::String, fn::Function)
        try
            fn()
        catch e
            if e isa CertRejectError
                passed += 1
                return
            end
            rethrow(e)
        end
        throw(CertRejectError("Negative control unexpectedly PASSED: " * name))
    end

    expect_reject("NC01_float_literal", () -> parse_strict_json("{\"q\": 1.25}"))
    expect_reject("NC02_dup_key", () -> parse_strict_json("{\"a\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC03_invalid_unicode", () -> parse_strict_json("{\"a\": \"\\uZZZZ\"}"))

    function mut_params(fn::Function)
        c = copy(base_cert)
        c["parameters"] = copy(base_cert["parameters"]::Dict{String, Any})
        fn(c)
        verify_cert_dict(c, pt)
    end

    expect_reject("NC04_sota_equal", () -> mut_params(c -> begin
        c["parameters"]["q_cert"] = string(LIVE_SOTA_Q)
        c["claimed_bound_exact"] = string(FUG_DEN) * "/" * string(LIVE_SOTA_Q)
    end))
    expect_reject("NC05_bound_mismatch", () -> mut_params(c -> (c["claimed_bound_exact"] = "3/1")))
    expect_reject("NC06_fugacity_order", () -> mut_params(c -> begin
        q_bad = parse_int_str(c["parameters"]["q1_mit_fresh"], "q1") + BigInt(1)
        c["parameters"]["q_cert"] = string(q_bad)
        c["claimed_bound_exact"] = string(FUG_DEN) * "/" * string(q_bad)
    end))
    expect_reject("NC07_subsolution_fail", () -> mut_params(c -> begin
        f_bad = parse_int_str(c["parameters"]["f_cert"], "f") + BigInt(10000000000000)
        c["parameters"]["f_cert"] = string(f_bad)
    end))
    expect_reject("NC08_contraction_fail", () -> mut_params(c -> begin
        c["parameters"]["r_num"] = "500"
        c["parameters"]["r_den"] = "1000"
    end))
    expect_reject("NC09_bad_r", () -> mut_params(c -> (c["parameters"]["r_num"] = "1000")))
    expect_reject("NC10_lam_41b_fail", () -> mut_params(c -> (c["parameters"]["lam_num"] = "170")))
    expect_reject("NC11_analytic_w1_fail", () -> begin
        pt2 = ParsedTables(pt.B1_lo + BigInt(1000000), pt.B1_hi, pt.C1_lo, pt.C1_hi, pt.U,
                           pt.I_fresh, pt.I_base, pt.F_fresh, pt.F_base, pt.V_base, pt.K_fresh, pt.K_base, pt.F_hi)
        verify_cert_dict(base_cert, pt2)
    end)
    expect_reject("NC12_enclosure_fail", () -> begin
        fh2 = copy(pt.F_hi); fh2[2] = copy(pt.F_hi[2]); fh2[2][1] = BigInt(0)
        pt2 = ParsedTables(pt.B1_lo, pt.B1_hi, pt.C1_lo, pt.C1_hi, pt.U,
                           pt.I_fresh, pt.I_base, pt.F_fresh, pt.F_base, pt.V_base, pt.K_fresh, pt.K_base, fh2)
        verify_cert_dict(base_cert, pt2)
    end)
    expect_reject("NC13_renewal_mass_fail", () -> mut_params(c -> (c["parameters"]["k_stage"] = BigInt(1))))
    expect_reject("NC14_q_too_low", () -> mut_params(c -> begin
        q_low = BigInt(7005158000000000000)
        c["parameters"]["q_cert"] = string(q_low)
        c["claimed_bound_exact"] = string(FUG_DEN) * "/" * string(q_low)
    end))
    expect_reject("NC15_forged_i2_pin", () -> begin
        if2 = copy(pt.I_fresh); if2[2] = pt.I_fresh[2] + BigInt(1000000)
        pt2 = ParsedTables(pt.B1_lo, pt.B1_hi, pt.C1_lo, pt.C1_hi, pt.U,
                           if2, pt.I_base, pt.F_fresh, pt.F_base, pt.V_base, pt.K_fresh, pt.K_base, pt.F_hi)
        verify_cert_dict(base_cert, pt2)
    end)
    expect_reject("NC16_forged_base_pin", () -> begin
        vb2 = copy(pt.V_base); vb2[4] = copy(pt.V_base[4]); vb2[4][1] = vb2[4][1] + BigInt(1)
        pt2 = ParsedTables(pt.B1_lo, pt.B1_hi, pt.C1_lo, pt.C1_hi, pt.U,
                           pt.I_fresh, pt.I_base, pt.F_fresh, pt.F_base, vb2, pt.K_fresh, pt.K_base, pt.F_hi)
        verify_cert_dict(base_cert, pt2)
    end)
    expect_reject("NC17_non_ascii_digits", () -> parse_int_str("\u0661\u0666\u0663", "nc17"))

    return passed
end

function main()
    t0 = time_ns()
    default_cert = joinpath(dirname(abspath(@__FILE__)), "c38a_lb_cert.json")
    skip_nc = false
    cert_path = default_cert
    for a in ARGS
        if a == "--no-nc"
            skip_nc = true
        else
            cert_path = a
        end
    end
    try
        req(isfile(cert_path), "Certificate file not found: " * cert_path)
        raw_bytes = read(cert_path)
        req(isvalid(String, raw_bytes), "Invalid UTF-8")
        raw_text = String(raw_bytes)
        part_checked = check_decoupled_partition_calibration()
        cert = parse_strict_json(raw_text)
        res = verify_cert_dict(cert)
        nc_count = skip_nc ? 0 : run_negative_controls(cert, res.pt)
        dt_ms = div(time_ns() - t0, UInt64(1000000))
        println("PARTITION_CALIBRATION_MASKS=", part_checked)
        println("ANALYTIC_W1_CHECKS=", res.w1_checks)
        println("Q_CERT=", res.q_cert)
        println("CLAIMED_MU_LOWER=", fmt_rat(res.claimed))
        println("CLAIMED_MU_DECIMAL=", rat_to_dec(res.claimed, 12))
        println("PURE_MASS_DECIMAL=", rat_to_dec(res.pure_mass, 12))
        println("H1_EXT_SCALED=", res.d_ext)
        println("TOTAL_MASS_DECIMAL=", rat_to_dec(res.total_mass, 12))
        println("MIN_SUBSOLUTION_SLACK=", res.min_slack)
        println("LIVE_SOTA_BEATEN=", fmt_rat(LIVE_SOTA))
        println("BUILTIN_NCS_REJECTED=", nc_count, "/17")
        println("ELAPSED_MS=", dt_ms)
        println("VERIFIED: C_38a_LB PASS")
        return 0
    catch e
        if e isa CertRejectError
            println("REJECTED: ", e.msg)
        else
            println("REJECTED: unexpected error: ", typeof(e), ": ", sprint(showerror, e))
        end
        return 1
    end
end

exit(main())
