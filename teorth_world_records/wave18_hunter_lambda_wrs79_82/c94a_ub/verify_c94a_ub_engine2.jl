#!/usr/bin/env julia
# Independent zero-float verifier (Engine 2: pure Base Julia, 0 using/import) for WR #82 (C_94a UB).
# Certifies C_94a <= 15691801/10000000 = 1.5691801 < 1.56919050005 (PR #1038) < 1.5691906494 ([Tir2026-94a], main),
# conditional on the [Kir2026]/[WU2026-94a-v6] Lean 4 structural reduction (no repo-level SPDX LICENSE in [WU2026-94a-v6], preserving upstream Apache-2.0/MIT/CC-BY-4.0 notices; zero CC-BY-NC-SA).
# Zero floats, zero BigFloat, zero setrounding, zero @assert, zero using/import.
# Every Int(...) narrowing cast on untrusted data is guarded by parse_bounded_int.

const MAX_JSON_DEPTH = 64
const MAX_INT_DIGITS = 2000
const MAX_RAT_LEN = 4096
const PINNED_BRIDGE_SHA256 = "a7318f13c805e40b78cb78e0c8fd161aa9fd3289c5de0f1b36e521b39d306b9f"

const RAT_ZERO = BigInt(0) // BigInt(1)
const RAT_ONE = BigInt(1) // BigInt(1)
const RAT_HALF = BigInt(1) // BigInt(2)
const RAT_THIRD = BigInt(1) // BigInt(3)
const RAT_TWO = BigInt(2) // BigInt(1)

struct VerificationError <: Exception
    msg::String
end

fail(msg::String) = throw(VerificationError(msg))

# ---------------------------------------------------------------------------
# Pure-Base FIPS 180-4 SHA-256 (zero external libraries, NIST self-tested)
# ---------------------------------------------------------------------------
const SHA256_K = UInt32[
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

mutable struct Sha256Ctx
    h::Vector{UInt32}
    buf::Vector{UInt8}
    buflen::Int
    total_bits::UInt64
end

function Sha256Ctx()
    return Sha256Ctx(
        UInt32[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
               0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19],
        zeros(UInt8, 64), 0, UInt64(0)
    )
end

@inline rotr32(x::UInt32, n::Int) = (x >>> n) | (x << (32 - n))

function sha256_compress!(ctx::Sha256Ctx, block::Vector{UInt8}, offset::Int)
    w = Vector{UInt32}(undef, 64)
    for t in 1:16
        idx = offset + 4 * (t - 1)
        w[t] = (UInt32(block[idx + 1]) << 24) | (UInt32(block[idx + 2]) << 16) |
               (UInt32(block[idx + 3]) << 8)  |  UInt32(block[idx + 4])
    end
    for t in 17:64
        s0 = xor(rotr32(w[t - 15], 7), rotr32(w[t - 15], 18), w[t - 15] >>> 3)
        s1 = xor(rotr32(w[t - 2], 17), rotr32(w[t - 2], 19), w[t - 2] >>> 10)
        w[t] = w[t - 16] + s0 + w[t - 7] + s1
    end
    a, b, c, d, e, f, g, h = ctx.h[1], ctx.h[2], ctx.h[3], ctx.h[4], ctx.h[5], ctx.h[6], ctx.h[7], ctx.h[8]
    for t in 1:64
        S1 = xor(rotr32(e, 6), rotr32(e, 11), rotr32(e, 25))
        ch = xor(e & f, (~e) & g)
        temp1 = h + S1 + ch + SHA256_K[t] + w[t]
        S0 = xor(rotr32(a, 2), rotr32(a, 13), rotr32(a, 22))
        maj = xor(a & b, a & c, b & c)
        temp2 = S0 + maj
        h = g; g = f; f = e; e = d + temp1
        d = c; c = b; b = a; a = temp1 + temp2
    end
    ctx.h[1] += a; ctx.h[2] += b; ctx.h[3] += c; ctx.h[4] += d
    ctx.h[5] += e; ctx.h[6] += f; ctx.h[7] += g; ctx.h[8] += h
end

function sha256_update!(ctx::Sha256Ctx, data::Vector{UInt8})
    n = length(data)
    ctx.total_bits += UInt64(n) * UInt64(8)
    pos = 1
    if ctx.buflen > 0
        need = 64 - ctx.buflen
        take = n < need ? n : need
        for k in 1:take
            ctx.buf[ctx.buflen + k] = data[pos + k - 1]
        end
        ctx.buflen += take
        pos += take
        if ctx.buflen == 64
            sha256_compress!(ctx, ctx.buf, 0)
            ctx.buflen = 0
        end
    end
    while pos + 63 <= n
        sha256_compress!(ctx, data, pos - 1)
        pos += 64
    end
    while pos <= n
        ctx.buflen += 1
        ctx.buf[ctx.buflen] = data[pos]
        pos += 1
    end
end

function sha256_hex(data::Vector{UInt8})::String
    ctx = Sha256Ctx()
    sha256_update!(ctx, data)
    bitlen = ctx.total_bits
    ctx.buflen += 1
    ctx.buf[ctx.buflen] = 0x80
    if ctx.buflen > 56
        while ctx.buflen < 64
            ctx.buflen += 1
            ctx.buf[ctx.buflen] = 0x00
        end
        sha256_compress!(ctx, ctx.buf, 0)
        ctx.buflen = 0
    end
    while ctx.buflen < 56
        ctx.buflen += 1
        ctx.buf[ctx.buflen] = 0x00
    end
    for k in 1:8
        shift = 64 - 8 * k
        ctx.buf[56 + k] = UInt8((bitlen >>> shift) & UInt64(0xff))
    end
    sha256_compress!(ctx, ctx.buf, 0)
    hexchars = "0123456789abcdef"
    out = Vector{UInt8}(undef, 64)
    idx = 1
    for word in ctx.h
        for s in 28:-4:0
            nib = Int((word >>> s) & UInt32(0x0f)) + 1
            out[idx] = codeunit(hexchars, nib)
            idx += 1
        end
    end
    return String(out)
end

sha256_str(s::String)::String = sha256_hex(Vector{UInt8}(codeunits(s)))

function sha256_self_test()
    if sha256_str("") != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        fail("SHA-256 NIST vector 1 failed")
    end
    if sha256_str("abc") != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        fail("SHA-256 NIST vector 2 failed")
    end
    if sha256_str("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") !=
       "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        fail("SHA-256 NIST vector 3 failed")
    end
end

# ---------------------------------------------------------------------------
# Strict Zero-Float RFC-8259 JSON Parser (pure Base Julia, byte-indexed UTF-8)
# ---------------------------------------------------------------------------
mutable struct StrictJsonParser
    bytes::Vector{UInt8}
    n::Int
    i::Int
end

function skip_ws!(p::StrictJsonParser)
    while p.i <= p.n
        b = p.bytes[p.i]
        if b == 0x20 || b == 0x09 || b == 0x0d || b == 0x0a
            p.i += 1
        else
            break
        end
    end
end

function parse_hex4!(p::StrictJsonParser)::UInt32
    if p.i + 3 > p.n
        fail("JSON truncated unicode escape")
    end
    val = UInt32(0)
    for k in 0:3
        b = p.bytes[p.i + k]
        if 0x30 <= b <= 0x39
            d = UInt32(b - 0x30)
        elseif 0x61 <= b <= 0x66
            d = UInt32(b - 0x57)
        elseif 0x41 <= b <= 0x46
            d = UInt32(b - 0x37)
        else
            fail("JSON invalid hex digit in unicode escape")
        end
        val = (val << 4) | d
    end
    p.i += 4
    return val
end

function push_utf8_cp!(out::Vector{UInt8}, cp::UInt32)
    if cp <= 0x7f
        push!(out, UInt8(cp))
    elseif cp <= 0x7ff
        push!(out, UInt8(0xc0 | (cp >>> 6)))
        push!(out, UInt8(0x80 | (cp & 0x3f)))
    elseif cp <= 0xffff
        push!(out, UInt8(0xe0 | (cp >>> 12)))
        push!(out, UInt8(0x80 | ((cp >>> 6) & 0x3f)))
        push!(out, UInt8(0x80 | (cp & 0x3f)))
    elseif cp <= 0x10ffff
        push!(out, UInt8(0xf0 | (cp >>> 18)))
        push!(out, UInt8(0x80 | ((cp >>> 12) & 0x3f)))
        push!(out, UInt8(0x80 | ((cp >>> 6) & 0x3f)))
        push!(out, UInt8(0x80 | (cp & 0x3f)))
    else
        fail("JSON invalid unicode codepoint")
    end
end

function parse_string!(p::StrictJsonParser)::String
    if p.i > p.n || p.bytes[p.i] != 0x22
        fail("JSON expected opening quote")
    end
    p.i += 1
    out = UInt8[]
    while p.i <= p.n
        b = p.bytes[p.i]
        p.i += 1
        if b == 0x22
            s = String(out)
            if !isvalid(s)
                fail("JSON invalid UTF-8 sequence in string")
            end
            return s
        elseif b < 0x20
            fail("JSON unescaped control character in string")
        elseif b == 0x5c
            if p.i > p.n
                fail("JSON truncated escape")
            end
            esc = p.bytes[p.i]
            p.i += 1
            if esc == 0x22; push!(out, 0x22)
            elseif esc == 0x5c; push!(out, 0x5c)
            elseif esc == 0x2f; push!(out, 0x2f)
            elseif esc == 0x62; push!(out, 0x08)
            elseif esc == 0x66; push!(out, 0x0c)
            elseif esc == 0x6e; push!(out, 0x0a)
            elseif esc == 0x72; push!(out, 0x0d)
            elseif esc == 0x74; push!(out, 0x09)
            elseif esc == 0x75
                code = parse_hex4!(p)
                if 0xd800 <= code <= 0xdbff
                    if p.i + 1 > p.n || p.bytes[p.i] != 0x5c || p.bytes[p.i + 1] != 0x75
                        fail("JSON lone high surrogate")
                    end
                    p.i += 2
                    low = parse_hex4!(p)
                    if !(0xdc00 <= low <= 0xdfff)
                        fail("JSON invalid low surrogate")
                    end
                    cp = UInt32(0x10000) + ((code - UInt32(0xd800)) << 10) + (low - UInt32(0xdc00))
                    push_utf8_cp!(out, cp)
                elseif 0xdc00 <= code <= 0xdfff
                    fail("JSON lone low surrogate")
                else
                    push_utf8_cp!(out, code)
                end
            else
                fail("JSON invalid escape sequence")
            end
        else
            push!(out, b)
        end
    end
    fail("JSON unterminated string")
end

function parse_integer!(p::StrictJsonParser)::BigInt
    start = p.i
    if p.bytes[p.i] == 0x2d
        p.i += 1
        if p.i > p.n
            fail("JSON trailing minus sign")
        end
    end
    if p.bytes[p.i] == 0x30
        p.i += 1
        if p.i <= p.n && (0x30 <= p.bytes[p.i] <= 0x39)
            fail("JSON leading zero in integer")
        end
    elseif 0x31 <= p.bytes[p.i] <= 0x39
        while p.i <= p.n && (0x30 <= p.bytes[p.i] <= 0x39)
            p.i += 1
        end
    else
        fail("JSON invalid integer")
    end
    if p.i <= p.n
        nxt = p.bytes[p.i]
        if nxt == 0x2e || nxt == 0x65 || nxt == 0x45
            fail("JSON floats and scientific notation are strictly forbidden")
        end
    end
    tok = String(p.bytes[start:(p.i - 1)])
    dig_len = (tok[1] == '-') ? (length(tok) - 1) : length(tok)
    if dig_len > MAX_INT_DIGITS
        fail("JSON integer exceeds maximum digit cap")
    end
    return parse(BigInt, tok)
end

function parse_array!(p::StrictJsonParser, depth::Int)::Vector{Any}
    p.i += 1
    skip_ws!(p)
    arr = Any[]
    if p.i <= p.n && p.bytes[p.i] == 0x5d
        p.i += 1
        return arr
    end
    while true
        push!(arr, parse_value!(p, depth))
        skip_ws!(p)
        if p.i > p.n
            fail("JSON unterminated array")
        end
        b = p.bytes[p.i]
        if b == 0x5d
            p.i += 1
            return arr
        elseif b == 0x2c
            p.i += 1
        else
            fail("JSON expected ',' or ']'")
        end
    end
end

function parse_object!(p::StrictJsonParser, depth::Int)::Dict{String, Any}
    p.i += 1
    skip_ws!(p)
    obj = Dict{String, Any}()
    if p.i <= p.n && p.bytes[p.i] == 0x7d
        p.i += 1
        return obj
    end
    while true
        skip_ws!(p)
        if p.i > p.n || p.bytes[p.i] != 0x22
            fail("JSON expected object key string")
        end
        key = parse_string!(p)
        if haskey(obj, key)
            fail("JSON duplicate key: " * key)
        end
        skip_ws!(p)
        if p.i > p.n || p.bytes[p.i] != 0x3a
            fail("JSON expected ':' after key")
        end
        p.i += 1
        obj[key] = parse_value!(p, depth)
        skip_ws!(p)
        if p.i > p.n
            fail("JSON unterminated object")
        end
        b = p.bytes[p.i]
        if b == 0x7d
            p.i += 1
            return obj
        elseif b == 0x2c
            p.i += 1
        else
            fail("JSON expected ',' or '}'")
        end
    end
end

function parse_value!(p::StrictJsonParser, depth::Int)::Any
    if depth > MAX_JSON_DEPTH
        fail("JSON nesting depth exceeded")
    end
    skip_ws!(p)
    if p.i > p.n
        fail("JSON unexpected EOF")
    end
    b = p.bytes[p.i]
    if b == 0x7b
        return parse_object!(p, depth + 1)
    elseif b == 0x5b
        return parse_array!(p, depth + 1)
    elseif b == 0x22
        return parse_string!(p)
    elseif b == 0x74
        if p.i + 3 <= p.n && p.bytes[p.i:p.i+3] == UInt8[0x74, 0x72, 0x75, 0x65]
            p.i += 4
            return true
        end
        fail("JSON invalid literal")
    elseif b == 0x66
        if p.i + 4 <= p.n && p.bytes[p.i:p.i+4] == UInt8[0x66, 0x61, 0x6c, 0x73, 0x65]
            p.i += 5
            return false
        end
        fail("JSON invalid literal")
    elseif b == 0x6e
        if p.i + 3 <= p.n && p.bytes[p.i:p.i+3] == UInt8[0x6e, 0x75, 0x6c, 0x6c]
            p.i += 4
            return nothing
        end
        fail("JSON invalid literal")
    elseif b == 0x2d || (0x30 <= b <= 0x39)
        return parse_integer!(p)
    else
        fail("JSON unexpected byte")
    end
end

function strict_json_loads(raw_bytes::Vector{UInt8})::Any
    if !isvalid(String, raw_bytes)
        fail("JSON invalid UTF-8 input")
    end
    p = StrictJsonParser(raw_bytes, length(raw_bytes), 1)
    skip_ws!(p)
    val = parse_value!(p, 0)
    skip_ws!(p)
    if p.i <= p.n
        fail("JSON trailing data")
    end
    return val
end

# ---------------------------------------------------------------------------
# Strict Type Guards, Bounded Int Casts, Exact Rational Parser & Formatting
# ---------------------------------------------------------------------------
function require_dict(v::Any, label::String)::Dict{String, Any}
    if !(v isa Dict{String, Any})
        fail(label * " must be object")
    end
    return v
end

function require_list(v::Any, label::String)::Vector{Any}
    if !(v isa Vector{Any})
        fail(label * " must be array")
    end
    return v
end

function require_str(v::Any, label::String)::String
    if !(v isa String)
        fail(label * " must be string")
    end
    return v
end

function require_bool(v::Any, label::String)::Bool
    if !(v isa Bool)
        fail(label * " must be boolean")
    end
    return v
end

function require_bigint(v::Any, label::String)::BigInt
    if !(v isa BigInt)
        fail(label * " must be integer")
    end
    return v
end

function parse_bounded_int(v::Any, lo::Int, hi::Int, label::String)::Int
    if !(v isa BigInt)
        fail(label * " must be integer")
    end
    if v < BigInt(lo) || v > BigInt(hi)
        fail(label * " out of bounds")
    end
    return Int(v)
end

function parse_ascii_bigint(tok::AbstractString, label::String, allow_neg::Bool)::BigInt
    bs = Vector{UInt8}(codeunits(String(tok)))
    if isempty(bs)
        fail(label * ": empty integer token")
    end
    pos = 1
    neg = false
    if bs[1] == 0x2d
        if !allow_neg
            fail(label * ": negative not allowed")
        end
        neg = true
        pos = 2
    end
    if pos > length(bs)
        fail(label * ": missing digits")
    end
    n_dig = length(bs) - pos + 1
    if n_dig > MAX_INT_DIGITS
        fail(label * ": integer too large")
    end
    if n_dig > 1 && bs[pos] == 0x30
        fail(label * ": leading zero")
    end
    for k in pos:length(bs)
        if !(0x30 <= bs[k] <= 0x39)
            fail(label * ": non-ASCII digit")
        end
    end
    val = parse(BigInt, String(bs[pos:end]))
    return neg ? -val : val
end

function parse_rat(v::Any, label::String)::Rational{BigInt}
    s = require_str(v, label)
    if isempty(s) || ncodeunits(s) > MAX_RAT_LEN
        fail(label * ": invalid rational length")
    end
    slash = findfirst(==('/'), s)
    if slash === nothing
        p = parse_ascii_bigint(s, label, true)
        return p // BigInt(1)
    end
    if findnext(==('/'), s, nextind(s, slash)) !== nothing
        fail(label * ": malformed rational")
    end
    p = parse_ascii_bigint(SubString(s, firstindex(s), prevind(s, slash)), label, true)
    q = parse_ascii_bigint(SubString(s, nextind(s, slash), lastindex(s)), label, false)
    if q <= 0
        fail(label * ": non-positive denominator")
    end
    return p // q
end

fmt_rat(q::Rational{BigInt})::String = string(numerator(q)) * "/" * string(denominator(q))

function fmt_dec(q::Rational{BigInt}, digits::Int)::String
    neg = q < RAT_ZERO
    q2 = neg ? -q : q
    scale = BigInt(10) ^ digits
    scaled = fld(numerator(q2) * scale, denominator(q2))
    whole = fld(scaled, scale)
    frac = scaled - whole * scale
    fstr = string(frac)
    pad = repeat("0", digits - length(fstr))
    return (neg ? "-" : "") * string(whole) * "." * pad * fstr
end

@inline ceil_int(q::Rational{BigInt}, D::BigInt)::BigInt = -fld(-numerator(q) * D, denominator(q))
@inline floor_int(q::Rational{BigInt}, D::BigInt)::BigInt = fld(numerator(q) * D, denominator(q))

# ---------------------------------------------------------------------------
# Exact Model Helpers, Dual Validation, and Sound Unbounded Knapsack Pricing
# ---------------------------------------------------------------------------
function bisect_left_desc(b::Vector{Rational{BigInt}}, x::Rational{BigInt})::Int
    # Matches Python bisect_left([-z for z in b], -x): returns 0-based k in 0..length(b)
    lo = 0
    hi = length(b)
    while lo < hi
        mid = (lo + hi) >>> 1
        if b[mid + 1] > x
            lo = mid + 1
        else
            hi = mid
        end
    end
    return lo
end

function small_allowance(row_dict::Dict{Int, Rational{BigInt}})::Rational{BigInt}
    largest = 0
    for k in keys(row_dict)
        if k > largest
            largest = k
        end
    end
    mean = RAT_ZERO
    disc = BigInt(largest - 1)
    for (cnt, sh) in row_dict
        mean += BigInt(cnt) * sh
        disc += BigInt(largest - cnt)
    end
    return (BigInt(length(row_dict) - 1) // BigInt(1)) + (disc // BigInt(1)) // mean
end

function compute_additive_bound(last_large::Int, end_n::Int, props::Vector{Dict{Int, Rational{BigInt}}}, bands_count::Int)::BigInt
    base = BigInt(6 * (last_large - 1) + 3 * length(props[end_n]) * bands_count)
    small_sum = RAT_ZERO
    for j in (last_large + 1):(end_n - 1)
        small_sum += small_allowance(props[j])
    end
    ceil_small = -fld(-numerator(small_sum), denominator(small_sum))
    return base + BigInt(14) + ceil_small
end

function validate_dual(props::Vector{Dict{Int, Rational{BigInt}}}, k::Int, is_large::Bool,
                       u::Rational{BigInt}, v::Rational{BigInt}, w::Rational{BigInt}, row_idx::Int)
    if !(RAT_ZERO <= u <= v <= RAT_ONE && RAT_ZERO <= w <= RAT_ONE)
        fail("row " * string(row_idx) * ": dual bounds violated")
    end
    if is_large
        row = props[k]
        a = get(row, 1, RAT_ZERO)
        d = row[2]
        if u * (RAT_ONE + d) + w * a < RAT_ONE
            fail("row " * string(row_idx) * ": dual regular singleton inequality violated")
        end
        if u * d + v < RAT_ONE
            fail("row " * string(row_idx) * ": dual convenient pair inequality violated")
        end
        if a * v + RAT_TWO * d * u + (RAT_ONE - w) * d < RAT_ONE
            fail("row " * string(row_idx) * ": dual matched pair inequality violated")
        end
    else
        if u != RAT_ZERO || v != RAT_ZERO
            fail("row " * string(row_idx) * ": small-threshold row must have u=v=0")
        end
    end
end

struct Envelope
    step::BigInt
    tv::Int64
    ts::BigInt
    dp::Vector{BigInt}
end

function price_exact_sound(items::Vector{Tuple{Rational{BigInt}, Rational{BigInt}}},
                           cap::Rational{BigInt}, rho::Rational{BigInt},
                           target::Rational{BigInt}, D_V::BigInt)::Bool
    budget = target - cap * rho
    if budget < RAT_ZERO
        return false
    end
    filtered = Tuple{Rational{BigInt}, Rational{BigInt}}[]
    for (s, v) in items
        if s < cap
            p_val = v - s * rho
            if p_val > RAT_ZERO
                push!(filtered, (s, p_val))
            end
        end
    end
    if isempty(filtered)
        return true
    end
    sort!(filtered, lt = (a, b) -> (a[1] < b[1]) || (a[1] == b[1] && a[2] > b[2]))
    entries = Tuple{Rational{BigInt}, Rational{BigInt}}[]
    best_p = RAT_ZERO
    for (s, p_val) in filtered
        if p_val > best_p
            push!(entries, (s, p_val))
            best_p = p_val
        end
    end
    b_int = floor_int(budget, D_V)
    if b_int < 0
        return false
    end
    pruned = Tuple{Rational{BigInt}, BigInt}[]
    mxv = BigInt(0)
    for (s, p_val) in entries
        vi = ceil_int(p_val, D_V)
        if vi > mxv
            push!(pruned, (s, vi))
            mxv = vi
        end
    end
    if isempty(pruned)
        return true
    end
    # pruned is strictly increasing in s AND strictly increasing in vi
    min_s = pruned[1][1]
    if cap <= RAT_TWO * min_s
        return pruned[end][2] <= b_int
    end
    if cap <= (BigInt(3) // BigInt(1)) * min_s
        if pruned[end][2] > b_int
            return false
        end
        hi = length(pruned)
        for lo_i in 1:length(pruned)
            s1, v1 = pruned[lo_i]
            while hi >= lo_i && s1 + pruned[hi][1] >= cap
                hi -= 1
            end
            if hi < lo_i
                break
            end
            if v1 + pruned[hi][2] > b_int
                return false
            end
        end
        return true
    end
    # Sort by decreasing exact rate vi / s: (v1 / s1 > v2 / s2) <=> v1 * s2 > v2 * s1
    sort!(pruned, lt = (a, b) -> (a[2] * b[1] > b[2] * a[1]))
    # Fast exact LP relaxation check: cap * (v0 / s0) <= b_int
    if cap * (pruned[1][2] // BigInt(1)) // pruned[1][1] <= (b_int // BigInt(1))
        return true
    end

    size_scale = denominator(cap)
    for (s, _) in pruned
        size_scale = lcm(size_scale, denominator(s))
    end
    m_len = length(pruned)
    sizes = Vector{BigInt}(undef, m_len)
    values = Vector{Int64}(undef, m_len)
    # Bounded exact Int64 profit cap (<= 10^15 << typemax(Int64) = 9.22e18)
    peak = Int64(parse_bounded_int(b_int, 0, 1000000000000000, "knapsack_peak"))
    for i in 1:m_len
        s, vi = pruned[i]
        sizes[i] = numerator(s) * fld(size_scale, denominator(s))
        if vi > b_int
            # Any single item with s < cap and vi > peak already violates target!
            return false
        end
        values[i] = Int64(parse_bounded_int(vi, 1, 1000000000000000, "knapsack_val"))
    end
    initial_room = numerator(cap) * fld(size_scale, denominator(cap)) - BigInt(1)
    if initial_room < 0
        return true
    end
    suf_min_s = Vector{BigInt}(undef, m_len + 1)
    suf_2min_s = Vector{BigInt}(undef, m_len + 1)
    suf_max_v = Vector{Int64}(undef, m_len + 1)
    suf_min_s[m_len + 1] = initial_room + BigInt(1)
    suf_2min_s[m_len + 1] = BigInt(2) * suf_min_s[m_len + 1]
    suf_max_v[m_len + 1] = Int64(0)
    for i in m_len:-1:1
        suf_min_s[i] = sizes[i] < suf_min_s[i + 1] ? sizes[i] : suf_min_s[i + 1]
        suf_2min_s[i] = BigInt(2) * suf_min_s[i]
        suf_max_v[i] = values[i] > suf_max_v[i + 1] ? values[i] : suf_max_v[i + 1]
    end

    visits = zeros(Int, m_len)
    envelopes = Dict{Int, Union{Nothing, Envelope}}()

    function build_envelope(first::Int)::Union{Nothing, Envelope}
        step = sizes[first]
        stop = first + 1
        while stop <= m_len
            finer = gcd(step, sizes[stop])
            if fld(initial_room, finer) > BigInt(4000)
                break
            end
            step = finer
            stop += 1
        end
        n_steps_big = fld(initial_room, step)
        if n_steps_big > BigInt(4000)
            return nothing
        end
        dp_len = parse_bounded_int(n_steps_big + BigInt(1), 1, 4001, "dp_len")
        tv = stop <= m_len ? values[stop] : Int64(0)
        ts = stop <= m_len ? sizes[stop] : BigInt(1)
        dp = [BigInt(0) for _ in 1:dp_len]
        opt_buf = BigInt(0)
        for i in first:(stop - 1)
            jump_big = fld(sizes[i], step)
            jump = parse_bounded_int(jump_big, 1, 4001, "dp_jump")
            gain = BigInt(values[i]) * ts - BigInt(tv) * sizes[i]
            for at in (jump + 1):dp_len
                Base.GMP.MPZ.add!(opt_buf, dp[at - jump], gain)
                if Base.GMP.MPZ.cmp(opt_buf, dp[at]) > 0
                    Base.GMP.MPZ.set!(dp[at], opt_buf)
                end
            end
        end
        return Envelope(step, tv, ts, dp)
    end

    # Pre-allocated scratch BigInt buffers & depth stack -> ZERO heap allocations inside walk!
    room_stack = [BigInt(0) for _ in 1:(m_len + 2)]
    Base.GMP.MPZ.set!(room_stack[1], initial_room)
    cnt_stack = [BigInt(0) for _ in 1:(m_len + 2)]
    lhs = BigInt(0)
    rhs = BigInt(0)
    tmp = BigInt(0)
    exceeded = Ref(false)

    function walk(depth::Int, j_in::Int, earned::Int64)
        if exceeded[]
            return
        end
        if earned > peak
            exceeded[] = true
            return
        end
        room = room_stack[depth]
        j = j_in
        while j <= m_len
            if Base.GMP.MPZ.cmp(room, suf_min_s[j]) < 0
                return
            end
            if Base.GMP.MPZ.cmp(room, suf_2min_s[j]) < 0
                if earned + suf_max_v[j] <= peak
                    return
                end
                for k_ in j:m_len
                    if Base.GMP.MPZ.cmp(sizes[k_], room) <= 0 && earned + values[k_] > peak
                        exceeded[] = true
                        return
                    end
                end
                return
            end
            sz = sizes[j]
            vl = values[j]
            rem_peak = peak - earned
            Base.GMP.MPZ.mul_si!(lhs, room, vl)
            Base.GMP.MPZ.mul_si!(rhs, sz, rem_peak)
            if Base.GMP.MPZ.cmp(lhs, rhs) <= 0
                return
            end
            visits[j] += 1
            if visits[j] == 64
                envelopes[j] = build_envelope(j)
            end
            env = get(envelopes, j, nothing)
            if env !== nothing
                Base.GMP.MPZ.fdiv_q!(tmp, room, env.step)
                idx = parse_bounded_int(tmp, 0, length(env.dp) - 1, "dp_idx") + 1
                extra = env.dp[idx]
                if env.tv == 0
                    Base.GMP.MPZ.set_si!(lhs, earned)
                    Base.GMP.MPZ.add!(lhs, extra)
                    if Base.GMP.MPZ.cmp_si(lhs, peak) > 0
                        exceeded[] = true
                    end
                    return
                end
                Base.GMP.MPZ.mul_si!(lhs, room, env.tv)
                Base.GMP.MPZ.add!(lhs, extra)
                Base.GMP.MPZ.mul_si!(rhs, env.ts, rem_peak)
                if Base.GMP.MPZ.cmp(lhs, rhs) <= 0
                    return
                end
            end
            cnt_buf = cnt_stack[depth]
            Base.GMP.MPZ.fdiv_q!(cnt_buf, room, sz)
            c_max = parse_bounded_int(cnt_buf, 0, 1000000000, "knapsack_cnt")
            if c_max >= 1
                if c_max > fld(rem_peak, vl)
                    exceeded[] = true
                    return
                end
                next_room = room_stack[depth + 1]
                Base.GMP.MPZ.mul_si!(tmp, sz, c_max)
                Base.GMP.MPZ.sub!(next_room, room, tmp)
                c_earn = earned + Int64(c_max) * vl
                for cnt_i in c_max:-1:1
                    walk(depth + 1, j + 1, c_earn)
                    if exceeded[]
                        return
                    end
                    if cnt_i > 1
                        Base.GMP.MPZ.add!(next_room, sz)
                        c_earn -= vl
                    end
                end
            end
            j += 1
        end
    end

    walk(1, 1, Int64(0))
    return !exceeded[]
end

# ---------------------------------------------------------------------------
# Full Certificate Verifier
# ---------------------------------------------------------------------------
function canonical_json_str(obj)::String
    if obj isa Dict{String, Any}
        ks = sort(collect(keys(obj)))
        parts = String[]
        for k in ks
            push!(parts, canonical_json_str(k) * ":" * canonical_json_str(obj[k]))
        end
        return "{" * join(parts, ",") * "}"
    elseif obj isa Vector
        return "[" * join([canonical_json_str(x) for x in obj], ",") * "]"
    elseif obj isa String
        io = IOBuffer()
        write(io, '"')
        for ch in obj
            o = UInt32(ch)
            if ch == '"'; write(io, "\\\"")
            elseif ch == '\\'; write(io, "\\\\")
            elseif ch == '\b'; write(io, "\\b")
            elseif ch == '\f'; write(io, "\\f")
            elseif ch == '\n'; write(io, "\\n")
            elseif ch == '\r'; write(io, "\\r")
            elseif ch == '\t'; write(io, "\\t")
            elseif o < 0x20
                hex = string(o, base=16, pad=4)
                write(io, "\\u" * hex)
            else
                write(io, ch)
            end
        end
        write(io, '"')
        return String(take!(io))
    elseif obj isa Bool
        return obj ? "true" : "false"
    elseif obj === nothing
        return "null"
    elseif obj isa Integer
        return string(obj)
    else
        fail("Unsupported type in canonical JSON")
    end
end

function verify_cert_object(cert_any::Any)::Dict{String, Any}
    cert = require_dict(cert_any, "root")
    if parse_bounded_int(get(cert, "schema_version", nothing), 1, 1, "schema_version") != 1
        fail("schema_version must be 1")
    end
    if parse_bounded_int(get(cert, "wr_number", nothing), 82, 82, "wr_number") != 82
        fail("wr_number must be 82")
    end
    if require_str(get(cert, "constant_id", nothing), "constant_id") != "94a"
        fail("constant_id must be '94a'")
    end
    if require_str(get(cert, "side", nothing), "side") != "upper_bound"
        fail("side must be 'upper_bound'")
    end
    uncond = require_bool(get(cert, "unconditional", nothing), "unconditional")
    if uncond != false
        fail("unconditional must be false (depends on external Apache-2.0/MIT Lean 4 structural reduction)")
    end
    scope = require_str(get(cert, "conditional_scope", nothing), "conditional_scope")
    if length(strip(scope)) < 20
        fail("conditional_scope missing or too short")
    end
    ub = require_dict(get(cert, "upstream_bridge", nothing), "upstream_bridge")
    ub_sha_actual = sha256_str(canonical_json_str(ub))
    bridge_pin = require_str(get(cert, "upstream_bridge_sha256", nothing), "upstream_bridge_sha256")
    if bridge_pin != PINNED_BRIDGE_SHA256 || ub_sha_actual != PINNED_BRIDGE_SHA256
        fail("upstream_bridge SHA-256 mismatch against pinned canonical bridge digest")
    end

    params = require_dict(get(cert, "parameters", nothing), "parameters")
    claimed_ub = parse_rat(get(params, "claimed_ub", nothing), "claimed_ub")
    sota_main_ub = parse_rat(get(params, "sota_main_ub", nothing), "sota_main_ub")
    sota_pr1038_ub = parse_rat(get(params, "sota_pr1038_ub", nothing), "sota_pr1038_ub")
    if sota_main_ub != BigInt(15691906494) // (BigInt(10) ^ 10)
        fail("sota_main_ub mismatch")
    end
    if sota_pr1038_ub != BigInt(156919050005) // (BigInt(10) ^ 11)
        fail("sota_pr1038_ub mismatch")
    end
    if claimed_ub <= RAT_ZERO
        fail("claimed_ub must be positive")
    end
    if !(claimed_ub < sota_main_ub && claimed_ub < sota_pr1038_ub)
        fail("claimed_ub does not strictly beat live main and PR #1038 SOTA")
    end

    if require_str(get(params, "closure_mode", nothing), "closure_mode") != "hybrid-uniform"
        fail("closure_mode must be 'hybrid-uniform'")
    end
    if require_str(get(params, "global_anchors_mode", nothing), "global_anchors_mode") != "width-scaled"
        fail("global_anchors_mode must be 'width-scaled'")
    end
    anchor_scale = parse_rat(get(params, "anchor_scale", nothing), "anchor_scale")
    if anchor_scale != RAT_ONE
        fail("anchor_scale must be 1/1")
    end
    gamma = parse_rat(get(params, "gamma", nothing), "gamma")
    active_w_min = parse_rat(get(params, "active_w_min", nothing), "active_w_min")
    x0 = parse_rat(get(params, "x0", nothing), "x0")
    x1 = parse_rat(get(params, "x1", nothing), "x1")
    if gamma != BigInt(11) // BigInt(20)
        fail("gamma must be 11/20")
    end
    if active_w_min != BigInt(3) // BigInt(5)
        fail("active_w_min must be 3/5")
    end
    if x0 != BigInt(31) // BigInt(100) || x1 != BigInt(349) // BigInt(1000)
        fail("active window [x0, x1] must be [31/100, 349/1000]")
    end
    D_V = require_bigint(get(params, "profit_scale_D", nothing), "profit_scale_D")
    if D_V < BigInt(10) ^ 6 || D_V > BigInt(10) ^ 18
        fail("profit_scale_D out of valid range [10^6, 10^18]")
    end

    raw_grid = require_list(get(params, "surcharge_grid", nothing), "surcharge_grid")
    if isempty(raw_grid)
        fail("surcharge_grid empty")
    end
    grid = Tuple{Rational{BigInt}, Rational{BigInt}}[]
    min_q_allowed = x1 > RAT_THIRD ? x1 : RAT_THIRD
    has_prev_q = false
    prev_q = RAT_ZERO
    max_eps = RAT_ZERO
    for (idx, entry) in enumerate(raw_grid)
        pair = require_list(entry, "surcharge_grid")
        if length(pair) != 2
            fail("surcharge_grid entry must have 2 elements")
        end
        q = parse_rat(pair[1], "surcharge_grid.q")
        eps = parse_rat(pair[2], "surcharge_grid.eps")
        if !(min_q_allowed < q < RAT_HALF)
            fail("surcharge_grid.q out of (max(1/3,x1), 1/2)")
        end
        if eps <= RAT_ZERO
            fail("surcharge_grid.eps must be > 0")
        end
        if RAT_TWO * eps + gamma > RAT_ONE
            fail("surcharge_grid violates 2*eps + gamma <= 1")
        end
        if has_prev_q && !(q < prev_q)
            fail("surcharge_grid.q not strictly decreasing")
        end
        has_prev_q = true
        prev_q = q
        if eps > max_eps
            max_eps = eps
        end
        push!(grid, (q, eps))
    end

    table = require_dict(get(cert, "table", nothing), "table")
    raw_bounds = require_list(get(table, "bounds", nothing), "table.bounds")
    if length(raw_bounds) < 3
        fail("bounds too short")
    end
    end_n = length(raw_bounds)
    b = Vector{Rational{BigInt}}(undef, end_n)
    for i in 1:end_n
        b[i] = parse_rat(raw_bounds[i], "bounds")
    end
    if b[1] != RAT_ONE || b[2] != RAT_HALF
        fail("bounds must start with [1/1, 1/2]")
    end
    if b[end_n] <= RAT_ZERO
        fail("last bound must be > 0")
    end
    for i in 1:(end_n - 1)
        if !(b[i] > b[i + 1])
            fail("bounds not strictly decreasing")
        end
    end
    last_large = -1
    for i in 1:end_n
        if b[i] == RAT_THIRD
            last_large = i - 1  # 0-based index matching Python b.index(THIRD)
            break
        end
    end
    if !(2 <= last_large < end_n - 1)
        fail("1/3 missing or invalid last_large index")
    end

    raw_reserves = require_list(get(table, "reserves", nothing), "table.reserves")
    if isempty(raw_reserves)
        fail("reserves empty")
    end
    res_len = length(raw_reserves)
    res = Vector{Rational{BigInt}}(undef, res_len)
    for i in 1:res_len
        q = parse_rat(raw_reserves[i], "reserves")
        if !(RAT_ZERO < q <= RAT_ONE)
            fail("reserves entry out of (0, 1]")
        end
        res[i] = q
    end

    raw_props = require_list(get(table, "proportions", nothing), "table.proportions")
    if length(raw_props) != end_n - 1
        fail("proportions length must equal end - 1")
    end
    props = [Dict{Int, Rational{BigInt}}() for _ in 1:end_n]
    cuts = Set{Rational{BigInt}}()
    push!(cuts, RAT_ZERO)
    for i in 2:end_n
        push!(cuts, b[i])
    end
    for j in 2:end_n
        row_list = require_list(raw_props[j - 1], "proportions")
        if isempty(row_list)
            fail("proportions row empty")
        end
        row_dict = Dict{Int, Rational{BigInt}}()
        row_sum = RAT_ZERO
        for entry in row_list
            pair = require_list(entry, "proportions entry")
            if length(pair) != 2
                fail("proportions entry must be [count, share]")
            end
            cnt = parse_bounded_int(pair[1], 1, 1000000, "proportions.count")
            sh = parse_rat(pair[2], "proportions.share")
            if sh <= RAT_ZERO
                fail("proportions share must be positive")
            end
            if haskey(row_dict, cnt)
                fail("proportions duplicate count")
            end
            row_dict[cnt] = sh
            row_sum += sh
        end
        if row_sum != RAT_ONE
            fail("proportions reserve balance sum != 1")
        end
        if j == end_n
            for cnt in keys(row_dict)
                if !(1 <= cnt <= res_len)
                    fail("proportions[end]: unknown reserve key")
                end
            end
        end
        if j <= last_large
            if !haskey(row_dict, 2)
                fail("proportions large class missing count 2")
            end
            for cnt in keys(row_dict)
                if cnt != 1 && cnt != 2
                    fail("proportions large class invalid count")
                end
            end
        end
        for cnt in keys(row_dict)
            # Note: 0-based b[j - 1] is 1-based b[j]
            vol = (j == end_n) ? res[cnt] : (BigInt(cnt) * b[j])
            if !(RAT_ZERO < vol <= RAT_ONE)
                fail("proportions volume exceeds (0, 1]")
            end
            m_vol = vol <= (RAT_ONE - vol) ? vol : (RAT_ONE - vol)
            push!(cuts, m_vol)
        end
        props[j] = row_dict
    end

    # PoolGeometry.shapeOK on ALL small pools j = last_large+1 .. end_n-1
    for j in (last_large + 1):(end_n - 1)
        ks = collect(keys(props[j]))
        m_len = BigInt(length(ks))
        J_max = BigInt(0)
        s_sum = BigInt(0)
        for cnt in ks
            bc = BigInt(cnt)
            if bc > J_max; J_max = bc; end
            s_sum += bc
        end
        b_prev = b[j]  # 0-based b[j - 1]
        for cnt in ks
            bc = BigInt(cnt)
            if bc * b_prev <= x1
                if BigInt(100) * bc > BigInt(40) * J_max
                    fail("PoolGeometry shapeOK cond1 failed")
                end
            end
        end
        if BigInt(100) * (BigInt(1) + s_sum) + BigInt(60) * m_len * J_max >
           BigInt(100) * (J_max + m_len * J_max) + BigInt(60) * J_max
            fail("PoolGeometry shapeOK cond2 failed")
        end
    end

    # Bands and hybrid-uniform minimum tiny fill B >= 1/2
    raw_bands = require_list(get(table, "bands", nothing), "table.bands")
    declared = Rational{BigInt}[]
    for v in raw_bands
        push!(declared, parse_rat(v, "bands"))
    end
    push!(declared, b[end_n])
    bands_count = length(declared)
    prev_edge = RAT_ZERO
    for edge in declared
        if !(prev_edge < edge)
            fail("bands not strictly increasing")
        end
        prev_edge = edge
    end

    has_B = false
    B_fill = RAT_ZERO
    lo_edge = RAT_ZERO
    for hi_edge in declared
        avg_band = RAT_ZERO
        for (cnt, sh) in props[end_n]
            cap_r = res[cnt]
            q_cnt = fld(numerator(cap_r) * denominator(hi_edge), denominator(cap_r) * numerator(hi_edge))
            v_vol = cap_r - hi_edge
            v_cnt = q_cnt * lo_edge
            load = v_vol >= v_cnt ? v_vol : v_cnt
            if load <= RAT_ZERO
                fail("hybrid-uniform tiny band load <= 0")
            end
            avg_band += sh * load
        end
        if !has_B || avg_band < B_fill
            B_fill = avg_band
            has_B = true
        end
        lo_edge = hi_edge
    end
    if B_fill < RAT_HALF
        fail("minimum tiny fill B < 1/2")
    end

    # Tiny weights
    raw_tw = require_list(get(table, "tiny_weights", nothing), "table.tiny_weights")
    tiny_factors = Dict{Tuple{Rational{BigInt}, Rational{BigInt}}, Rational{BigInt}}()
    for entry in raw_tw
        trip = require_list(entry, "tiny_weights")
        if length(trip) != 3
            fail("tiny_weights entry must have 3 elements")
        end
        tx = parse_rat(trip[1], "tiny_weights.x")
        ty = parse_rat(trip[2], "tiny_weights.y")
        tq = parse_rat(trip[3], "tiny_weights.q")
        if tq < RAT_ONE
            fail("tiny_weights factor < 1")
        end
        key = (tx, ty)
        if haskey(tiny_factors, key)
            fail("tiny_weights duplicate interval")
        end
        tiny_factors[key] = tq
    end

    # Duals
    raw_duals = require_list(get(table, "duals", nothing), "table.duals")
    if isempty(raw_duals)
        fail("duals empty")
    end
    n_rows = length(raw_duals)
    rows = Vector{NTuple{5, Rational{BigInt}}}(undef, n_rows)
    for t_idx in 1:n_rows
        r5 = require_list(raw_duals[t_idx], "duals")
        if length(r5) != 5
            fail("duals row must have 5 elements")
        end
        rows[t_idx] = (
            parse_rat(r5[1], "duals.x"),
            parse_rat(r5[2], "duals.y"),
            parse_rat(r5[3], "duals.u"),
            parse_rat(r5[4], "duals.v"),
            parse_rat(r5[5], "duals.w"),
        )
    end

    if rows[1][1] != RAT_ZERO || rows[n_rows][2] != RAT_HALF
        fail("duals must partition [0, 1/2]")
    end
    ends_set = Set{Rational{BigInt}}()
    push!(ends_set, RAT_ZERO)
    row_pair_set = Set{Tuple{Rational{BigInt}, Rational{BigInt}}}()
    for t_idx in 1:n_rows
        rx, ry, _, _, _ = rows[t_idx]
        if !(rx < ry)
            fail("duals x >= y")
        end
        if t_idx < n_rows && ry != rows[t_idx + 1][1]
            fail("duals interval gap/overlap")
        end
        push!(ends_set, ry)
        push!(row_pair_set, (rx, ry))
    end
    for c_val in cuts
        if !(c_val in ends_set)
            fail("cut missing from duals partition endpoints")
        end
    end
    for pair_key in keys(tiny_factors)
        if !(pair_key in row_pair_set)
            fail("tiny_weights key not in duals rows")
        end
    end

    # Pre-pass: check ALL rows' dual, active, and anchor constraints BEFORE pricing
    row_k = Vector{Int}(undef, n_rows)
    row_large = Vector{Bool}(undef, n_rows)
    row_on = Vector{Bool}(undef, n_rows)
    row_anc_j = zeros(Int, n_rows)
    row_anc_split = Vector{Rational{BigInt}}(undef, n_rows)
    row_anc_beta = Vector{Rational{BigInt}}(undef, n_rows)
    active_count = 0

    for t_idx in 1:n_rows
        rx, ry, ru, rv, rw = rows[t_idx]
        k = bisect_left_desc(b, rx)
        if k < 2
            fail("invalid threshold class k < 2")
        end
        is_large = k <= last_large
        validate_dual(props, k, is_large, ru, rv, rw, t_idx - 1)
        on = (rx >= x0 && ry <= x1)
        row_k[t_idx] = k
        row_large[t_idx] = is_large
        row_on[t_idx] = on
        if on
            active_count += 1
            if !(RAT_ZERO <= gamma <= rw && active_w_min <= rw)
                fail("active row w below gamma or active_w_min")
            end
            if rw + max_eps + (rv - ru) > RAT_ONE
                fail("active row violates w + max_eps + (v - u) <= 1")
            end
        elseif ry <= RAT_THIRD
            ja = bisect_left_desc(b, (RAT_ONE - ry) // BigInt(2))
            if 2 <= ja <= last_large
                # 0-based b[ja] is b[ja + 1]; 0-based b[ja - 1] is b[ja]
                b_ja = b[ja + 1]
                b_ja_prev = b[ja]
                split = RAT_ONE - ry - b_ja_prev
                if (RAT_ONE - RAT_TWO * b_ja_prev) <= rx && b_ja < split < b_ja_prev
                    if anchor_scale * (split - b_ja) > RAT_ONE
                        fail("global anchor discount > 1")
                    end
                    beta = anchor_scale * (RAT_ONE - rw) * (split - b_ja)
                    if !(RAT_ZERO <= beta <= RAT_ONE - rw)
                        fail("global anchor beta out of [0, 1-w]")
                    end
                    row_anc_j[t_idx] = ja
                    row_anc_split[t_idx] = split
                    row_anc_beta[t_idx] = beta
                end
            end
        end
    end

    # Build exact class tables
    function surcharge(rv_vol::Rational{BigInt})::Rational{BigInt}
        best = RAT_ZERO
        for (cut_q, eps) in grid
            if rv_vol > RAT_ONE - cut_q && eps > best
                best = eps
            end
        end
        return best
    end

    tables_e = [Rational{BigInt}[] for _ in 1:end_n]
    tables_cfs = [NTuple{3, Rational{BigInt}}[] for _ in 1:end_n]
    for j in 2:end_n
        row_dict = props[j]
        ts = Tuple{Rational{BigInt}, Rational{BigInt}}[]
        if j == end_n
            den = B_fill
            for (cnt, sh) in row_dict
                push!(ts, (res[cnt], sh // den))
            end
        else
            den = RAT_ZERO
            for (cnt, sh) in row_dict
                den += BigInt(cnt) * sh
            end
            b_prev = b[j]  # 0-based b[j - 1]
            for (cnt, sh) in row_dict
                push!(ts, (BigInt(cnt) * b_prev, sh // den))
            end
        end
        sort!(ts, lt = (a, c) -> (a[1] < c[1]) || (a[1] == c[1] && a[2] < c[2]))
        e_set = Set{Rational{BigInt}}()
        for (a_val, _) in ts
            push!(e_set, a_val <= (RAT_ONE - a_val) ? a_val : (RAT_ONE - a_val))
        end
        e_sorted = sort!(collect(e_set))
        cfs = NTuple{3, Rational{BigInt}}[]
        pts = Rational{BigInt}[BigInt(-1) // BigInt(1)]
        append!(pts, e_sorted)
        for x_pt in pts
            c_val = RAT_ZERO
            d_val = RAT_ZERO
            bump = RAT_ZERO
            for (a_val, z_val) in ts
                if a_val <= RAT_HALF || a_val >= RAT_ONE - x_pt
                    c_val += z_val
                end
                if RAT_HALF < a_val < RAT_ONE - x_pt
                    d_val += z_val
                    bump += z_val * surcharge(a_val)
                elseif a_val <= x_pt
                    d_val -= z_val
                end
            end
            reb = RAT_ZERO
            if j > last_large
                X_sum = RAT_ZERO
                for (a_val, z_val) in ts
                    if a_val <= x_pt
                        X_sum += z_val
                    end
                end
                if X_sum > RAT_ZERO
                    for (y0_q, rate) in grid
                        Y_sum = RAT_ZERO
                        for (a_val, z_val) in ts
                            if x_pt < a_val <= y0_q
                                Y_sum += z_val
                            end
                        end
                        cand = rate * X_sum
                        cap_g = gamma * Y_sum
                        m_val = cand <= cap_g ? cand : cap_g
                        if m_val > reb
                            reb = m_val
                        end
                    end
                end
            end
            push!(cfs, (c_val, d_val, bump - reb))
        end
        tables_e[j] = e_sorted
        tables_cfs[j] = cfs
    end

    # Pre-check derived_witness BEFORE expensive 3,000-row knapsack loop
    extra_hist = 0
    for j in (last_large + 1):(end_n - 1)
        extra_hist += length(props[j])
    end
    extra_hist += bands_count * length(props[end_n])
    allowance_base = compute_additive_bound(last_large, end_n, props, bands_count)
    total_basic = allowance_base + BigInt(extra_hist)

    dw = require_dict(get(cert, "derived_witness", nothing), "derived_witness")
    if parse_bounded_int(get(dw, "end", nothing), 1, 1000000, "dw.end") != end_n
        fail("derived_witness.end mismatch")
    end
    if parse_bounded_int(get(dw, "last_large", nothing), 1, 1000000, "dw.last_large") != last_large
        fail("derived_witness.last_large mismatch")
    end
    if parse_bounded_int(get(dw, "reserves_count", nothing), 1, 1000000, "dw.reserves_count") != res_len
        fail("derived_witness.reserves_count mismatch")
    end
    if parse_bounded_int(get(dw, "bands_count", nothing), 1, 1000000, "dw.bands_count") != bands_count
        fail("derived_witness.bands_count mismatch")
    end
    if parse_bounded_int(get(dw, "rows_count", nothing), 1, 1000000, "dw.rows_count") != n_rows
        fail("derived_witness.rows_count mismatch")
    end
    if parse_bounded_int(get(dw, "active_rows_count", nothing), 0, 1000000, "dw.active_rows_count") != active_count
        fail("derived_witness.active_rows_count mismatch")
    end
    if parse_bounded_int(get(dw, "tiny_reserve_types", nothing), 1, 1000000, "dw.tiny_reserve_types") != length(props[end_n])
        fail("derived_witness.tiny_reserve_types mismatch")
    end
    if parse_bounded_int(get(dw, "extra_history", nothing), 0, 100000000, "dw.extra_history") != extra_hist
        fail("derived_witness.extra_history mismatch")
    end
    if require_bigint(get(dw, "allowance_base", nothing), "dw.allowance_base") != allowance_base
        fail("derived_witness.allowance_base mismatch")
    end
    if require_bigint(get(dw, "total_additive_basic", nothing), "dw.total_additive_basic") != total_basic
        fail("derived_witness.total_additive_basic mismatch")
    end
    if parse_rat(get(dw, "min_tiny_fill_B", nothing), "dw.min_tiny_fill_B") != B_fill
        fail("derived_witness.min_tiny_fill_B mismatch")
    end

    # Pass 2: Sweep all 3,000 rows using O(1) monotone pointer advancement
    # ptrs[j] is 1-based index into tables_cfs[j]; starts at 1 (corresponding to x_pt = -1)
    ptrs = ones(Int, end_n)
    lens_e = [length(tables_e[j]) for j in 1:end_n]
    gap_target = claimed_ub - RAT_ONE

    for t_idx in 1:n_rows
        rx, ry, ru, rv, rw = rows[t_idx]
        k = row_k[t_idx]
        is_large = row_large[t_idx]
        on = row_on[t_idx]
        unit = Tuple{Rational{BigInt}, Rational{BigInt}}[(RAT_HALF, rw)]
        gap = Tuple{Rational{BigInt}, Rational{BigInt}}[]
        rho = RAT_ZERO
        for j in 2:end_n
            ej = tables_e[j]
            pj = ptrs[j]
            lj = lens_e[j]
            while pj <= lj && ej[pj] <= rx
                pj += 1
            end
            ptrs[j] = pj
            if j == k && is_large
                bj = b[j + 1]  # 0-based b[j]
                push!(unit, (rx, rv))
                if bj < rx
                    push!(unit, (bj, ru))
                end
                push!(gap, (bj, ru))
                continue
            end
            c_val, d_val, ex_val = tables_cfs[j][pj]
            cost = d_val != RAT_ZERO ? (c_val + d_val * rw) : c_val
            if on && ex_val != RAT_ZERO
                cost = cost + ex_val
            end
            if j == end_n
                if !(RAT_ZERO <= cost <= RAT_TWO)
                    fail("tiny density outside [0, 2]")
                end
                tf = get(tiny_factors, (rx, ry), RAT_ONE)
                rho = cost * tf
            else
                bj = b[j + 1]  # 0-based b[j]
                item = (bj, cost)
                push!(unit, item)
                if j >= k
                    push!(gap, item)
                end
            end
        end
        if on
            for (q_cut, eps) in grid
                push!(unit, (RAT_ONE - q_cut, rw + eps))
            end
        elseif row_anc_j[t_idx] > 0
            ja = row_anc_j[t_idx]
            split = row_anc_split[t_idx]
            beta = row_anc_beta[t_idx]
            bj = b[ja + 1]
            dj = props[ja][2]
            expected_base = RAT_ONE // (RAT_ONE + dj)
            # Python unit[ja - 1] (0-based) == Julia unit[ja] (1-based)
            if unit[ja] != (bj, expected_base)
                fail("global anchor domain mismatch")
            end
            low_val = (RAT_ONE - dj * beta) // (RAT_ONE + dj)
            unit[ja] = (bj, low_val)
            push!(unit, (split, low_val + beta))
        end

        if !price_exact_sound(unit, RAT_ONE, rho, claimed_ub, D_V)
            fail("row " * string(t_idx - 1) * ": whole-bin knapsack pricing exceeds claimed_ub")
        end
        if !price_exact_sound(gap, ry, rho, gap_target, D_V)
            fail("row " * string(t_idx - 1) * ": gap knapsack pricing exceeds claimed_ub - 1")
        end
        if (t_idx >= 2400 && (t_idx & 3) == 0) || (t_idx & 31) == 0
            GC.gc(true)
        end
    end

    return Dict{String, Any}(
        "bridge_pin" => bridge_pin,
        "end_n" => end_n,
        "last_large" => last_large,
        "reserves_count" => res_len,
        "bands_count" => bands_count,
        "tiny_types" => length(props[end_n]),
        "rows_count" => n_rows,
        "active_rows" => active_count,
        "knapsacks" => 2 * n_rows,
        "B_fill" => B_fill,
        "allowance_base" => allowance_base,
        "extra_hist" => extra_hist,
        "total_basic" => total_basic,
        "claimed_ub" => claimed_ub,
        "sota_main_ub" => sota_main_ub,
        "sota_pr1038_ub" => sota_pr1038_ub,
        "gain_main" => sota_main_ub - claimed_ub,
        "gain_pr1038" => sota_pr1038_ub - claimed_ub,
    )
end

# ---------------------------------------------------------------------------
# 20 Built-In Adversarial Negative Controls (shallow-cloned for fast execution)
# ---------------------------------------------------------------------------
function clone_shell(base::Dict{String, Any})::Dict{String, Any}
    c = copy(base)
    ub = copy(base["upstream_bridge"]::Dict{String, Any})
    if haskey(ub, "bridge_files_sha256") && ub["bridge_files_sha256"] isa Dict{String, Any}
        ub["bridge_files_sha256"] = copy(ub["bridge_files_sha256"]::Dict{String, Any})
    end
    c["upstream_bridge"] = ub
    p = copy(base["parameters"]::Dict{String, Any})
    sg_src = p["surcharge_grid"]::Vector{Any}
    p["surcharge_grid"] = Any[copy(x::Vector{Any}) for x in sg_src]
    c["parameters"] = p
    c["derived_witness"] = copy(base["derived_witness"]::Dict{String, Any})
    t = copy(base["table"]::Dict{String, Any})
    t["bounds"] = copy(t["bounds"]::Vector{Any})
    t["reserves"] = copy(t["reserves"]::Vector{Any})
    t["bands"] = copy(t["bands"]::Vector{Any})
    t["proportions"] = copy(t["proportions"]::Vector{Any})
    t["tiny_weights"] = copy(t["tiny_weights"]::Vector{Any})
    t["duals"] = copy(t["duals"]::Vector{Any})
    c["table"] = t
    return c
end

function run_negative_controls(base_cert::Dict{String, Any})::Tuple{Int, Int}
    rejected = 0
    total = 0

    raw_cases = [
        ("NC-01_json_float", "{\"a\": 1.0}"),
        ("NC-02_json_sci", "{\"a\": 1e3}"),
        ("NC-03_json_dup_key", "{\"a\": 1, \"a\": 2}"),
        ("NC-04_json_trailing", "{\"a\": 1} junk"),
        ("NC-19_huge_int", "{\"a\": " * repeat("9", 2500) * "}"),
    ]
    for (name, payload) in raw_cases
        total += 1
        got_err = false
        try
            obj = strict_json_loads(Vector{UInt8}(codeunits(payload)))
            verify_cert_object(obj)
        catch e
            if e isa VerificationError
                got_err = true
            else
                rethrow(e)
            end
        end
        if !got_err
            fail("negative control " * name * " was NOT rejected")
        end
        rejected += 1
    end

    function test_mut(name::String, mutator::Function)
        total += 1
        mut = clone_shell(base_cert)
        mutator(mut)
        got_err = false
        try
            verify_cert_object(mut)
        catch e
            if e isa VerificationError
                got_err = true
            else
                rethrow(e)
            end
        end
        if !got_err
            fail("negative control " * name * " was NOT rejected")
        end
        rejected += 1
    end

    test_mut("NC-05_bad_unconditional", c -> (c["unconditional"] = true))
    test_mut("NC-06_bad_bridge_pin", c -> (c["upstream_bridge_sha256"] = repeat("0", 64)))
    test_mut("NC-07_unjustified_ub", c -> ((c["parameters"]::Dict{String, Any})["claimed_ub"] = "156919050005/100000000000"))
    test_mut("NC-08_bad_closure", c -> ((c["parameters"]::Dict{String, Any})["closure_mode"] = "volume"))
    test_mut("NC-09_bad_surcharge_grid", c -> (((c["parameters"]::Dict{String, Any})["surcharge_grid"]::Vector{Any})[10] = Any["753/2000", "1/4"]))
    test_mut("NC-10_bad_bounds_order", c -> begin
        bs = (c["table"]::Dict{String, Any})["bounds"]::Vector{Any}
        bs[11] = bs[10]
    end)
    test_mut("NC-11_bad_reserve_balance", c -> begin
        ps = (c["table"]::Dict{String, Any})["proportions"]::Vector{Any}
        row0 = Any[copy(x::Vector{Any}) for x in (ps[1]::Vector{Any})]
        (row0[1]::Vector{Any})[2] = "1/1000000"
        ps[1] = row0
    end)
    test_mut("NC-12_bad_pool_geometry", c -> begin
        ps = (c["table"]::Dict{String, Any})["proportions"]::Vector{Any}
        ps[982] = Any[Any[BigInt(80), "1/2"], Any[BigInt(150), "1/2"]]
    end)
    test_mut("NC-13_bad_tiny_fill_B", c -> begin
        rs = (c["table"]::Dict{String, Any})["reserves"]::Vector{Any}
        (c["table"]::Dict{String, Any})["reserves"] = Any["1/100" for _ in 1:length(rs)]
    end)
    test_mut("NC-14_bad_interval_gap", c -> begin
        ds = (c["table"]::Dict{String, Any})["duals"]::Vector{Any}
        r0 = copy(ds[1]::Vector{Any})
        r0[2] = "1/3000"
        ds[1] = r0
    end)
    test_mut("NC-15_missing_cut", c -> begin
        ds = (c["table"]::Dict{String, Any})["duals"]::Vector{Any}
        # Merge 1-based rows 1855 and 1856 (0-based 1854 and 1855) dropping cut 1/3
        r0 = copy(ds[1855]::Vector{Any})
        r1 = ds[1856]::Vector{Any}
        r0[2] = r1[2]
        new_ds = Any[]
        append!(new_ds, ds[1:1854])
        push!(new_ds, r0)
        append!(new_ds, ds[1857:end])
        (c["table"]::Dict{String, Any})["duals"] = new_ds
    end)
    test_mut("NC-16_bad_dual_ineq", c -> begin
        ds = (c["table"]::Dict{String, Any})["duals"]::Vector{Any}
        rl = copy(ds[end]::Vector{Any})
        rl[3] = "0/1"
        rl[4] = "0/1"
        ds[end] = rl
    end)
    test_mut("NC-17_bad_active_w_min", c -> begin
        ds = (c["table"]::Dict{String, Any})["duals"]::Vector{Any}
        ra = copy(ds[1343]::Vector{Any})
        ra[5] = "29/50"
        ds[1343] = ra
    end)
    test_mut("NC-18_row0_pricing_fail", c -> begin
        ds = (c["table"]::Dict{String, Any})["duals"]::Vector{Any}
        r0 = ds[1]::Vector{Any}
        tw = (c["table"]::Dict{String, Any})["tiny_weights"]::Vector{Any}
        push!(tw, Any[r0[1], r0[2], "2/1"])
    end)
    test_mut("NC-20_forged_upstream_bridge", c -> begin
        ub = c["upstream_bridge"]::Dict{String, Any}
        ub["license"] = "FORGED_CC_BY_NC_SA_4_0"
    end)

    return (rejected, total)
end

function main()::Int
    cert_path = length(ARGS) >= 1 ? abspath(ARGS[1]) : joinpath(@__DIR__, "c94a_ub_cert.json")
    try
        sha256_self_test()
        raw_bytes = read(cert_path)
        cert_sha = sha256_hex(raw_bytes)
        cert_any = strict_json_loads(raw_bytes)
        res = verify_cert_object(cert_any)
        nc_rej, nc_tot = run_negative_controls(cert_any::Dict{String, Any})
        if nc_rej != nc_tot
            fail("negative controls incomplete")
        end
        println("C_94a UB INDEPENDENT VERIFICATION")
        println("CERT_SHA256: ", cert_sha)
        println("BRIDGE_PIN_SHA256: ", res["bridge_pin"])
        println("UNCONDITIONAL: false")
        println("TABLE: end=", res["end_n"], " last_large=", res["last_large"],
                " reserves=", res["reserves_count"], " bands=", res["bands_count"],
                " tiny_types=", res["tiny_types"])
        println("ROWS: total=", res["rows_count"], " active=", res["active_rows"],
                " knapsacks=", res["knapsacks"])
        println("MIN_TINY_FILL_B_DEC12: ", fmt_dec(res["B_fill"]::Rational{BigInt}, 12))
        println("ADDITIVE: allowance=", res["allowance_base"], " extra_history=", res["extra_hist"],
                " total_basic=", res["total_basic"])
        println("CLAIMED_UB: ", fmt_rat(res["claimed_ub"]::Rational{BigInt}))
        println("CLAIMED_UB_DEC12: ", fmt_dec(res["claimed_ub"]::Rational{BigInt}, 12))
        println("SOTA_MAIN_UB: ", fmt_rat(res["sota_main_ub"]::Rational{BigInt}))
        println("SOTA_PR1038_UB: ", fmt_rat(res["sota_pr1038_ub"]::Rational{BigInt}))
        println("GAIN_VS_MAIN: ", fmt_rat(res["gain_main"]::Rational{BigInt}))
        println("GAIN_VS_PR1038: ", fmt_rat(res["gain_pr1038"]::Rational{BigInt}))
        println("NEGATIVE_CONTROLS: ", nc_rej, "/", nc_tot, " REJECTED")
        println("VERDICT: PASS")
        return 0
    catch e
        if e isa VerificationError
            println("REJECTED: ", e.msg)
            return 1
        elseif e isa SystemError
            println("REJECTED: I/O error: ", e.prefix)
            return 1
        else
            println("REJECTED: internal error: ", typeof(e))
            return 1
        end
    end
end

exit(main())
