#!/usr/bin/env julia
#=
Engine 2 Independent Zero-Float Pure-Base Verifier for C_33a Lower Bound
(Binary Ihara Constant A(2) over F_2).

Zero external packages, zero using/import, zero Float16/Float32/Float64,
zero BigFloat/setrounding, zero @assert, zero hardcoded OS paths.
Uses ONLY Julia Core/Base BigInt and Rational{BigInt}.

Verifies unconditionally:
    A(2) >= 1073741822 / 3004733081 = 0.357350151595...
strictly beating live teorth/optimizationproblems SOTA [SDP2026-33a]
    16382 / 45843 = 0.357350086163...
by +6.5432e-8.
=#

const MAX_INT_BITS = 512
const LIVE_SOTA = BigInt(16382) // BigInt(45843)
const PIN_PBW_DEGREES_SHA256 = "1246325021e78e53b2ec3e9b140604414e2ee03efa017a6f5a96e83a4a8dd9f3"
const EXPECTED_PBW_COUNT = 22
const MAX_COMPANION_P = 9

# ---------------------------------------------------------------------------
# Pure-Base FIPS 180-4 Streaming SHA-256 (zero using/import, zero floats)
# ---------------------------------------------------------------------------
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

function sha256_update_bytes!(ctx::Sha256Ctx, data::Vector{UInt8})
    for byte in data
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

function sha256_hex_bytes(data::Vector{UInt8})::String
    ctx = Sha256Ctx()
    sha256_update_bytes!(ctx, data)
    return sha256_hexdigest!(ctx)
end

function sha256_hex_str(s::String)::String
    ctx = Sha256Ctx()
    sha256_update_str!(ctx, s)
    return sha256_hexdigest!(ctx)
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
    elseif c == 't' && match_literal!(sc, "true")
        return true
    elseif c == 'f' && match_literal!(sc, "false")
        return false
    elseif c == 'n' && match_literal!(sc, "null")
        return nothing
    else
        throw(CertRejectError("unexpected JSON token starting with: " * string(c)))
    end
end

function parse_strict_json(raw_text::String)::Dict{String, Any}
    sc = JsonScanner(raw_text, firstindex(raw_text), lastindex(raw_text))
    val = parse_json_value!(sc)
    skip_ws!(sc)
    req(sc.pos > sc.len, "trailing content after JSON root")
    req(val isa Dict{String, Any}, "Top-level JSON must be an object")
    return val::Dict{String, Any}
end

function bit_len_bigint(v::BigInt)::Int
    a = abs(v)
    return a == 0 ? 0 : ndigits(a; base=2)
end

function parse_int_str(val::Any, label::String)::BigInt
    req(val isa String, label * ": must be integer string")
    s = strip(val::String)
    req(!isempty(s), label * ": empty integer string")
    idx = firstindex(s)
    if s[idx] == '-'
        idx = nextind(s, idx)
        req(idx <= lastindex(s), label * ": bare minus sign")
    end
    p = idx
    while p <= lastindex(s)
        ch = s[p]
        req(isascii(ch) && ('0' <= ch <= '9'), label * ": invalid ASCII integer '" * String(s) * "'")
        p = nextind(s, p)
    end
    v = tryparse(BigInt, s)
    req(v !== nothing, label * ": failed BigInt parse")
    bv = v::BigInt
    req(bit_len_bigint(bv) <= MAX_INT_BITS, label * ": integer exceeds bit cap")
    return bv
end

function parse_exact_int(val::Any, label::String)::BigInt
    req(val isa BigInt, label * ": must be JSON integer")
    bv = val::BigInt
    req(bit_len_bigint(bv) <= MAX_INT_BITS, label * ": integer exceeds bit cap")
    return bv
end

function parse_exact_rat(val::Any, label::String)::Rational{BigInt}
    req(val isa String, label * ": must be rational string")
    s = String(strip(val::String))
    req(!isempty(s), label * ": empty rational string")
    for ch in s
        req(ch != '.' && ch != 'e' && ch != 'E' && ch != ' ' && ch != '\t' && ch != '\n' && ch != '\r' && ch != '+',
            label * ": forbidden char in rational")
    end
    if occursin('/', s)
        parts = split(s, '/')
        req(length(parts) == 2, label * ": malformed fraction")
        num = parse_int_str(String(parts[1]), label * ".num")
        den = parse_int_str(String(parts[2]), label * ".den")
        req(den > 0, label * ": denominator must be > 0")
        return num // den
    end
    return parse_int_str(s, label) // BigInt(1)
end

function frac_to_dec_floor(q::Rational{BigInt}, digits::Int)::String
    scale = BigInt(10)^digits
    v = fld(numerator(q) * scale, denominator(q))
    neg = v < 0
    if neg
        v = -v
    end
    whole, frac = divrem(v, scale)
    sign = neg ? "-" : ""
    fstr = string(frac)
    if length(fstr) < digits
        fstr = repeat("0", digits - length(fstr)) * fstr
    end
    return sign * string(whole) * "." * fstr
end

function fmt_rat(q::Rational{BigInt})::String
    return denominator(q) == 1 ? string(numerator(q)) : string(numerator(q)) * "/" * string(denominator(q))
end

# ---------------------------------------------------------------------------
# Exact Ihara Binary Cut & Golod-Shafarevich Arithmetic
# ---------------------------------------------------------------------------
function popcount_exact(n::BigInt)::Int
    req(n >= 0, "popcount requires non-negative integer")
    cnt = 0
    x = n
    while x > 0
        if (x & BigInt(1)) == BigInt(1)
            cnt += 1
        end
        x >>= 1
    end
    return cnt
end

function high_weight(j::Int, m::BigInt)::Int
    mask = (BigInt(1) << j) - BigInt(1)
    q = m >> j
    return Int(q) + popcount_exact(m & mask)
end

function entries_for_level(a::BigInt, b::BigInt, j::Int)::Vector{BigInt}
    if j == 0
        return BigInt[BigInt(4)]
    end
    powj = BigInt(1) << j
    lo = fld(a * powj, b) + BigInt(1)
    hi = fld(a * (powj + BigInt(1)), b)
    out = BigInt[]
    m = lo
    while m <= hi
        if (m & BigInt(1)) == BigInt(1)
            push!(out, m)
        end
        m += BigInt(1)
    end
    return out
end

function compute_price_functions(x::Rational{BigInt}, pbw_degrees::Vector{Int})
    one_r = BigInt(1) // BigInt(1)
    h = (one_r + x) * (one_r + x * x)
    A = ((one_r + x)^2) * ((one_r + x * x)^3)
    req(h > 0 && A > 0, "Invalid denominator in price functions")
    H_vals = Vector{Rational{BigInt}}(undef, MAX_COMPANION_P + 2)
    for v in 0:(MAX_COMPANION_P + 1)
        cnt = 6 * (v + 1)
        if cnt > EXPECTED_PBW_COUNT
            cnt = EXPECTED_PBW_COUNT
        end
        prod = one_r
        for i in 1:cnt
            prod *= (one_r + x^pbw_degrees[i])
        end
        H_vals[v + 1] = prod
    end
    u_arr = Vector{Rational{BigInt}}(undef, MAX_COMPANION_P + 1)
    u_arr[1] = x * ((one_r - x) / A + x / h)
    for k in 0:(MAX_COMPANION_P - 1)
        s = one_r / h
        for v in 0:(k - 1)
            s += (x^(2 * v + 2)) / H_vals[v + 1]
        end
        s += (x^(2 * k + 3)) / H_vals[k + 1]
        u_arr[k + 2] = s
    end
    cstar = one_r - (one_r - x) * (x^3) / h
    return cstar, u_arr
end

function verify_cert_dict(cert::Dict{String, Any})
    req(get(cert, "schema_version", nothing) == "c33a_ihara_lb_v1", "Unexpected schema_version")
    req(get(cert, "constant_id", nothing) == "33a", "Unexpected constant_id")
    req(get(cert, "side", nothing) == "lower_bound", "Unexpected side")

    # 1. Verify PBW slot degrees against hardcoded SHA-256 pin FIRST
    pbw_raw = get(cert, "pbw_slot_degrees", nothing)
    req(pbw_raw isa Vector{Any} && length(pbw_raw) == EXPECTED_PBW_COUNT, "pbw_slot_degrees must have length 22")
    pbw_degrees = Int[]
    for (i, v) in enumerate(pbw_raw)
        bv = parse_exact_int(v, "pbw_slot_degrees[" * string(i - 1) * "]")
        req(BigInt(1) <= bv <= BigInt(8), "pbw_slot_degrees out of range 1..8")
        push!(pbw_degrees, Int(bv))
    end
    pbw_canon = "PBW_DEG_EIGHT_V1:" * join([string(x) for x in pbw_degrees], ",") * "\n"
    pbw_sha = sha256_hex_str(pbw_canon)
    req(pbw_sha == PIN_PBW_DEGREES_SHA256, "PBW slot degrees SHA-256 pin mismatch: " * pbw_sha)

    prov = get(cert, "provenance", nothing)
    req(prov isa Dict{String, Any}, "provenance must be object")
    req(get(prov, "pbw_slot_degrees_sha256", nothing) == PIN_PBW_DEGREES_SHA256, "provenance pin mismatch")

    # 2. Parse and validate periodic binary cut
    cut = get(cert, "cut", nothing)
    req(cut isa Dict{String, Any}, "cut must be object")
    P_b = parse_exact_int(get(cut, "period_P", nothing), "cut.period_P")
    W_b = parse_exact_int(get(cut, "hamming_weight_W", nothing), "cut.hamming_weight_W")
    j0_b = parse_exact_int(get(cut, "j0_periodic_start", nothing), "cut.j0_periodic_start")
    req(BigInt(1) <= P_b <= BigInt(128), "cut.period_P out of safe range 1..128")
    req(BigInt(1) <= W_b <= P_b, "cut.hamming_weight_W out of range 1..P")
    req(BigInt(1) <= j0_b <= BigInt(128), "cut.j0_periodic_start out of safe range 1..128")
    P = Int(P_b); W = Int(W_b); j0 = Int(j0_b)

    cyc = parse_int_str(get(cut, "frac_int", nothing), "cut.frac_int")
    a = parse_int_str(get(cut, "a", nothing), "cut.a")
    b = parse_int_str(get(cut, "b", nothing), "cut.b")
    bits = get(cut, "bits_msb_first", nothing)
    req(bits isa String && length(bits) == P && isascii(bits), "cut.bits_msb_first invalid")
    bits_val = BigInt(0)
    for ch in bits
        req(ch == '0' || ch == '1', "cut.bits_msb_first must be binary")
        bits_val = (bits_val << 1) + (ch == '1' ? BigInt(1) : BigInt(0))
    end

    req(b == (BigInt(1) << P) - BigInt(1), "b must equal 2^P - 1 for pure periodic cut")
    req(BigInt(0) < cyc < b, "frac_int must lie strictly in (0, 2^P - 1)")
    req(bits_val == cyc, "bits_msb_first does not match frac_int")
    req(popcount_exact(cyc) == W, "hamming_weight_W does not match popcount(frac_int)")
    req(a == BigInt(2) * b + cyc, "a must equal 2*b + frac_int")
    req(BigInt(2) * b < a && a < BigInt(3) * b, "cut must satisfy 2 < a/b < 3")
    req(BigInt(191) * b <= BigInt(64) * a, "cut violates Eight.Symbols.adapted_of_cut (191*b <= 64*a)")
    req(BigInt(11) * b <= BigInt(4) * a, "cut violates Three.Symbols.adapted_of_cut (11*b <= 4*a)")

    pow_j0 = BigInt(1) << j0
    req(a < (BigInt(3) * b - a) * pow_j0, "j0 too small for upper late bound m < 3*2^j")
    req(fld(a * pow_j0, b) + BigInt(1) >= BigInt(2) * pow_j0 + BigInt(3), "j0 too small for lower late bound")
    req(a * (BigInt(1) << P) - b * a == a, "Algebraic shift identity failed")

    # 3. Parse exact rational t in (0, 1) and claimed bound
    t_frac = parse_exact_rat(get(cert, "test_parameter_t", nothing), "test_parameter_t")
    req(t_frac > 0 && t_frac < 1, "test_parameter_t must lie in (0, 1)")
    claimed = parse_exact_rat(get(cert, "claimed_ihara_lb", nothing), "claimed_ihara_lb")

    # 4. Enumerate and classify EVERY row across [0, j0 + P - 1]
    cstar, u_arr = compute_price_functions(t_frac, pbw_degrees)
    init_price = BigInt(0) // BigInt(1)
    per_price = BigInt(0) // BigInt(1)
    computed_init = Tuple{String, Int, BigInt, Int, Int}[]
    computed_per = Tuple{String, Int, BigInt, Int, Int}[]
    max_p_seen = 0
    total_rows = 0

    for j in 0:(j0 + P - 1)
        ms = entries_for_level(a, b, j)
        req(!isempty(ms), "Empty entry set at level j=" * string(j))
        powj = BigInt(1) << j
        for m in ms
            total_rows += 1
            if a * powj < b * (m - BigInt(1))
                req(m > BigInt(3), "Companion m<=3")
                diff = b * (m - BigInt(1)) - a * powj
                p = 0
                while diff * (BigInt(1) << p) <= b
                    p += 1
                    req(p <= MAX_COMPANION_P, "Companion gap p > 9")
                end
                req(b < diff * (BigInt(1) << p) && diff * (BigInt(1) << p) < BigInt(2) * b, "Companion bracket failed")
                if p > max_p_seen
                    max_p_seen = p
                end
                sh = high_weight(j, m - BigInt(3)) + 3
                term = (t_frac^sh) * u_arr[p + 1]
                row_rec = ("companion", j, m, sh, p)
            else
                req(j > 0 && (m & BigInt(1)) == BigInt(1) && m < BigInt(3) * powj, "Anchor preconditions failed")
                sh = high_weight(j, m)
                term = (t_frac^sh) * cstar
                row_rec = ("anchor", j, m, sh, 0)
            end
            if j < j0
                init_price += term
                push!(computed_init, row_rec)
            else
                per_price += term
                push!(computed_per, row_rec)
            end
        end
    end

    # Exact TypePeriod shift checks across [j0, j0 + P - 1]
    shift_checks = 0
    for j in j0:(j0 + P - 1)
        ms0 = entries_for_level(a, b, j)
        ms1 = entries_for_level(a, b, j + P)
        powj = BigInt(1) << j
        expected_ms1 = [m + powj * a for m in ms0]
        req(ms1 == expected_ms1, "entry_shift failed at j=" * string(j))
        for m in ms0
            req(BigInt(2) * powj <= m - BigInt(3) && m < BigInt(3) * powj, "late bounds failed")
            m_next = m + powj * a
            req(high_weight(j + P, m_next) == high_weight(j, m) + W, "weight_shift failed")
            req(high_weight(j + P, m_next - BigInt(3)) == high_weight(j, m - BigInt(3)) + W, "coin_shift failed")
            req(b * (m_next - BigInt(1)) - a * (BigInt(1) << (j + P)) == b * (m - BigInt(1)) - a * powj, "distance_shift failed")
            shift_checks += 1
        end
    end

    function check_row_list(raw_list::Any, expected::Vector{Tuple{String, Int, BigInt, Int, Int}}, label::String)
        req(raw_list isa Vector{Any} && length(raw_list) == length(expected), label * ": length mismatch")
        for i in 1:length(expected)
            item = raw_list[i]
            req(item isa Dict{String, Any}, label * ": item must be object")
            rj_b = parse_exact_int(get(item, "j", nothing), label * ".j")
            req(BigInt(0) <= rj_b <= BigInt(1000000), label * ".j out of safe range")
            rj = Int(rj_b)
            rm = parse_int_str(get(item, "m", nothing), label * ".m")
            rkind = get(item, "kind", nothing)
            req(rkind isa String, label * ".kind must be string")
            rsh_b = parse_exact_int(get(item, "shift", nothing), label * ".shift")
            req(BigInt(-1000000) <= rsh_b <= BigInt(1000000), label * ".shift out of safe range")
            rsh = Int(rsh_b)
            rp_b = parse_exact_int(get(item, "p", nothing), label * ".p")
            req(BigInt(-1000000) <= rp_b <= BigInt(1000000), label * ".p out of safe range")
            rp = Int(rp_b)
            req((rkind::String, rj, rm, rsh, rp) == expected[i], label * ": row mismatch")
        end
    end

    check_row_list(get(cert, "rows_initial", nothing), computed_init, "rows_initial")
    check_row_list(get(cert, "rows_periodic", nothing), computed_per, "rows_periodic")

    # 5. Exact rational sign test 1 - 3*t + 7*R < 0
    one_r = BigInt(1) // BigInt(1)
    denom_per = one_r - t_frac^W
    req(denom_per > 0, "1 - t^W must be > 0")
    R_exact = init_price + per_price / denom_per
    sign_val = one_r - BigInt(3) * t_frac + BigInt(7) * R_exact
    req(sign_val < 0, "Golod-Shafarevich sign test failed: 1 - 3t + 7R >= 0")

    # 6. Exact Ihara lower bound & live SOTA strict comparison
    ihara_exact = (BigInt(10) * b) // (BigInt(7) * (a + b))
    req(claimed == ihara_exact, "claimed_ihara_lb does not equal exact 10*b/(7*(a+b))")
    req(claimed > LIVE_SOTA, "claimed_ihara_lb does not strictly beat live SOTA 16382/45843")

    return (
        P=P, W=W, j0=j0, a=a, b=b, t_frac=t_frac,
        max_p=max_p_seen, total_rows=total_rows, shift_checks=shift_checks,
        sign_val=sign_val, ihara_exact=ihara_exact, gain=ihara_exact - LIVE_SOTA,
    )
end

function run_negative_controls(valid_cert::Dict{String, Any})::Int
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
        throw(CertRejectError("Negative control " * name * " FAILED (was unexpectedly accepted)"))
    end

    function mut(fn::Function)
        c = deepcopy(valid_cert)
        fn(c)
        verify_cert_dict(c)
    end

    expect_reject("NC01_dup_key_top", () -> parse_strict_json("{\"a\": 1, \"a\": 2}"))
    expect_reject("NC02_dup_key_nested", () -> parse_strict_json("{\"x\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC03_json_float", () -> parse_strict_json("{\"t\": 0.43139}"))
    expect_reject("NC04_json_sci", () -> parse_strict_json("{\"t\": 4e-1}"))
    expect_reject("NC05_json_nan", () -> parse_strict_json("{\"t\": NaN}"))
    expect_reject("NC06_lone_surrogate", () -> parse_strict_json("{\"s\": \"\\uD800\"}"))
    expect_reject("NC07_unicode_digits", () -> parse_int_str("\u0661\u0662\u0663", "nc07"))
    expect_reject("NC08_raw_int_str", () -> mut(c -> (c["cut"]["a"] = BigInt(1609367004))))
    expect_reject("NC09_bit_cap", () -> parse_int_str(repeat("9", 200), "nc09"))
    expect_reject("NC10_pbw_pin_tamper", () -> mut(c -> (c["pbw_slot_degrees"][1] = BigInt(2))))
    expect_reject("NC11_cut_below_191_64", () -> mut(function(c)
        c["cut"]["period_P"] = BigInt(7)
        c["cut"]["bits_msb_first"] = "1111101"
        c["cut"]["frac_int"] = "125"
        c["cut"]["hamming_weight_W"] = BigInt(6)
        c["cut"]["b"] = "127"
        c["cut"]["a"] = "379"
    end))
    expect_reject("NC12_overclaimed_bound", () -> mut(function(c)
        cl = parse_exact_rat(c["claimed_ihara_lb"], "cl")
        c["claimed_ihara_lb"] = string(numerator(cl) + BigInt(1)) * "/" * string(denominator(cl))
    end))
    expect_reject("NC13_live_sota_equality", () -> mut(function(c)
        c["cut"]["period_P"] = BigInt(13)
        c["cut"]["hamming_weight_W"] = BigInt(10)
        c["cut"]["bits_msb_first"] = "1111111101100"
        c["cut"]["frac_int"] = "8172"
        c["cut"]["b"] = "8191"
        c["cut"]["a"] = "24554"
        c["claimed_ihara_lb"] = "16382/45843"
    end))
    expect_reject("NC14_sign_test_fail_t", () -> mut(c -> (c["test_parameter_t"] = "1/2")))
    expect_reject("NC15_companion_gap_gt9", () -> mut(function(c)
        bits = "111111111101110"
        P = length(bits)
        cyc = BigInt(0)
        for ch in bits
            cyc = (cyc << 1) + (ch == '1' ? BigInt(1) : BigInt(0))
        end
        b = (BigInt(1) << P) - BigInt(1)
        a = BigInt(2) * b + cyc
        c["cut"]["period_P"] = BigInt(P)
        c["cut"]["bits_msb_first"] = bits
        c["cut"]["frac_int"] = string(cyc)
        c["cut"]["hamming_weight_W"] = BigInt(popcount_exact(cyc))
        c["cut"]["b"] = string(b)
        c["cut"]["a"] = string(a)
        c["cut"]["j0_periodic_start"] = BigInt(13)
    end))
    expect_reject("NC16_row_shift_tamper", () -> mut(c -> (c["rows_periodic"][1]["shift"] = BigInt(99))))
    expect_reject("NC17_small_j0", () -> mut(c -> (c["cut"]["j0_periodic_start"] = BigInt(5))))

    return passed
end

function main()
    # Self-verify NIST FIPS 180-4 SHA-256 test vector ("abc")
    req(sha256_hex_str("abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", "SHA-256 NIST self-test failed")

    default_cert = joinpath(@__DIR__, "c33a_lb_cert.json")
    skip_nc = false
    cert_path = default_cert
    for arg in ARGS
        if arg == "--no-nc"
            skip_nc = true
        else
            cert_path = arg
        end
    end

    try
        req(isfile(cert_path), "Certificate file not found: " * cert_path)
        raw_bytes = read(cert_path)
        sha = sha256_hex_bytes(raw_bytes)
        raw_text = String(copy(raw_bytes))
        req(isvalid(raw_text), "Invalid UTF-8 in certificate")
        cert = parse_strict_json(raw_text)
        res = verify_cert_dict(cert)
        nc_count = skip_nc ? 0 : run_negative_controls(cert)
        println("CERT_SHA256=", sha)
        println("PBW_PIN_SHA256=", PIN_PBW_DEGREES_SHA256)
        println("CUT_A=", res.a)
        println("CUT_B=", res.b)
        println("PERIOD_P=", res.P)
        println("WEIGHT_W=", res.W)
        println("J0_PERIODIC=", res.j0)
        println("TEST_T=", fmt_rat(res.t_frac))
        println("MAX_COMPANION_P=", res.max_p)
        println("CLASSIFIED_ROWS=", res.total_rows)
        println("SHIFT_IDENTITY_CHECKS=", res.shift_checks)
        println("SIGN_TEST_NEG_FLOOR15=", frac_to_dec_floor(res.sign_val, 15))
        println("CLAIMED_IHARA_LB=", fmt_rat(res.ihara_exact))
        println("CLAIMED_IHARA_DEC15=", frac_to_dec_floor(res.ihara_exact, 15))
        println("LIVE_SOTA_BEATEN=", fmt_rat(LIVE_SOTA))
        println("GAIN_DEC15=", frac_to_dec_floor(res.gain, 15))
        println("BUILTIN_NCS_REJECTED=", nc_count, "/17")
        println("VERIFIED: C_33a_LB PASS")
        return 0
    catch e
        if e isa CertRejectError
            println("REJECTED: ", e.msg)
            return 1
        end
        println("REJECTED: unexpected error: ", typeof(e), ": ", e)
        return 1
    end
end

exit(main())
