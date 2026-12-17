#!/usr/bin/env julia
#=
Engine 2 Independent Zero-Float Pure-Stdlib Verifier for C_4b Lower Bound
(Furstenberg-Sarkozy Square-Difference Constant).

Zero external packages, zero using/import, zero Float16/Float32/Float64,
zero BigFloat/setrounding, zero @assert, zero hardcoded OS paths.
Uses ONLY Julia Core/Base BigInt, Rational{BigInt}, and UInt64 bitsets.

Verifies C_4b >= 7580764655429/10000000000000 = 0.7580764655429 strictly beating
live teorth/optimizationproblems SOTA [Tir2026-4b] 303230586217/400000000000
= 0.7580764655425 by +4.0e-13.
=#

const SCALE_BITS = 160
const SCALE = BigInt(1) << SCALE_BITS
const LIVE_SOTA_NUM = BigInt(303230586217)
const LIVE_SOTA_DEN = BigInt(400000000000)
const LIVE_SOTA = LIVE_SOTA_NUM // LIVE_SOTA_DEN
const MAX_INT_BITS = 512
const ALLOWED_PALEY_PRIMES = Set{Int}([3, 7, 11, 31, 59, 103])
# Hardcoded canonical SHA-256 pin for [Chen2026] (19, 23) chords_437 table (DEF-THETA-C4B-01)
const PIN_CHORDS_437_SHA256 = "3ae319e8c1ca249769bc09e5938085fa2de5ba192b1102f1e8bcda57b7871849"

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
                    req(isascii(h), "non-ASCII char in \\u escape")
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
            req(UInt32(c) >= UInt32(0x20), "unescaped control character in JSON string")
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
# Strict Exact Integer & Rational Parsers (BigInt only, bit-capped)
# ---------------------------------------------------------------------------
function bitlen(n::BigInt)::Int
    n == 0 && return 0
    return ndigits(abs(n); base=2)
end

function is_digits_only(s::AbstractString)::Bool
    isempty(s) && return false
    for ch in s
        if !('0' <= ch <= '9')
            return false
        end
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

function parse_exact_int(val::Any, label::String)::Int
    req(val isa BigInt, label * ": must be JSON integer")
    bv = val::BigInt
    req(bitlen(bv) <= MAX_INT_BITS, label * ": bit length exceeded")
    req(BigInt(typemin(Int)) <= bv <= BigInt(typemax(Int)), label * ": Int range exceeded")
    return Int(bv)
end

function parse_exact_rat(val::Any, label::String)::Rational{BigInt}
    req(val isa String, label * ": must be rational string")
    s = strip(val::String)
    req(!isempty(s), label * ": empty string")
    for ch in s
        if ch == '.' || ch == 'e' || ch == 'E' || ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r' || ch == '+'
            throw(CertRejectError(label * ": forbidden char in rational string"))
        end
    end
    idx = findfirst('/', s)
    if idx !== nothing
        parts = split(s, '/')
        req(length(parts) == 2, label * ": malformed fraction")
        num = parse_int_str(String(parts[1]), label * ".num")
        den = parse_int_str(String(parts[2]), label * ".den")
        req(den > 0, label * ": denominator <= 0")
        return num // den
    end
    return parse_int_str(s, label) // BigInt(1)
end

# ---------------------------------------------------------------------------
# Pure-Integer Exact 2^160 Outward-Rounded Log and Power Bounds
# ---------------------------------------------------------------------------
function int_lcm_list(vals::Vector{BigInt})::BigInt
    res = BigInt(1)
    for v in vals
        g = gcd(res, v)
        res = div(res, g) * v
    end
    return res
end

function ceil_div(a::BigInt, b::BigInt)::BigInt
    req(b > 0, "ceil_div: nonpositive denominator")
    return cld(a, b)
end

function unit_log(a::BigInt, b::BigInt)::Tuple{BigInt, BigInt}
    req(b > 0 && b <= a && a <= 2 * b, "unit_log: argument out of [1, 2]")
    if a == b
        return (BigInt(0), BigInt(0))
    end
    lo = fld((a - b) * SCALE, a + b)
    hi = ceil_div((a - b) * SCALE, a + b)
    step_lo = fld(lo * lo, SCALE)
    step_hi = ceil_div(hi * hi, SCALE)
    acc_lo = BigInt(0)
    acc_hi = BigInt(0)
    for j in 0:39
        d = BigInt(2 * j + 1)
        acc_lo += fld(lo, d)
        acc_hi += ceil_div(hi, d)
        lo = fld(lo * step_lo, SCALE)
        hi = ceil_div(hi * step_hi, SCALE)
    end
    tail = ceil_div(BigInt(2) * hi * SCALE, BigInt(81) * (SCALE - step_hi))
    return (BigInt(2) * acc_lo, BigInt(2) * acc_hi + tail)
end

const LOG2_BOUNDS = unit_log(BigInt(2), BigInt(1))

struct LPCache
    log_cache::Dict{Rational{BigInt}, Tuple{BigInt, BigInt}}
    pow_cache::Dict{Tuple{Rational{BigInt}, Rational{BigInt}}, BigInt}
end

make_lp_cache() = LPCache(
    Dict{Rational{BigInt}, Tuple{BigInt, BigInt}}(),
    Dict{Tuple{Rational{BigInt}, Rational{BigInt}}, BigInt}(),
)

function log_bounds(cache::LPCache, x::Rational{BigInt})::Tuple{BigInt, BigInt}
    if haskey(cache.log_cache, x)
        return cache.log_cache[x]
    end
    req(x > 0, "log_bounds: nonpositive argument")
    a = numerator(x)
    b = denominator(x)
    k = bitlen(a) - bitlen(b)
    if k < 0
        a = a << (-k)
    else
        b = b << k
    end
    if a < b
        a = a << 1
        k -= 1
    end
    lo, hi = unit_log(a, b)
    kb = BigInt(k)
    res = if k >= 0
        (lo + kb * LOG2_BOUNDS[1], hi + kb * LOG2_BOUNDS[2])
    else
        (lo + kb * LOG2_BOUNDS[2], hi + kb * LOG2_BOUNDS[1])
    end
    cache.log_cache[x] = res
    return res
end

function power_lower(cache::LPCache, x::Rational{BigInt}, f::Rational{BigInt})::BigInt
    key = (x, f)
    if haskey(cache.pow_cache, key)
        return cache.pow_cache[key]
    end
    req(x > 0 && x <= 1 && f >= 0, "power_lower: domain error")
    if x == 1 || f == 0
        cache.pow_cache[key] = SCALE
        return SCALE
    end
    lb = log_bounds(cache, x)[1]
    z = ceil_div((-lb) * numerator(f), denominator(f))
    req(z >= 0 && z <= BigInt(2) * SCALE, "power_lower: exponent z out of [0, 2]")
    lo = SCALE
    hi = SCALE
    for k in 45:-1:1
        sk = SCALE * BigInt(k)
        new_lo = SCALE - ceil_div(z * hi, sk)
        new_hi = SCALE - fld(z * lo, sk)
        lo, hi = new_lo, new_hi
    end
    req(lo >= 0, "power_lower: negative lower bound")
    cache.pow_cache[key] = lo
    return lo
end

# ---------------------------------------------------------------------------
# Module Verification Subroutines
# ---------------------------------------------------------------------------
function is_prime_int(n::Int)::Bool
    n < 2 && return false
    d = 2
    while d <= div(n, d)
        n % d == 0 && return false
        d += 1
    end
    return true
end

function verify_paley_chains(raw_chains::Any)::Vector{Tuple{Int, Vector{Int}}}
    req(raw_chains isa Vector{Any} && length(raw_chains) == 6, "Expected 6 Paley prime chains")
    seen_p = Set{Int}()
    out = Tuple{Int, Vector{Int}}[]
    for entry in raw_chains::Vector{Any}
        req(entry isa Vector{Any} && length(entry) == 2, "Malformed Paley chain entry")
        p = parse_exact_int(entry[1], "paley.p")
        # Enforce Paley prime whitelist BEFORE primality test or residue loops (DEF-THETA-C4B-03 / P24b)
        req(p in ALLOWED_PALEY_PRIMES, "Paley p not in allowed prime set {3,7,11,31,59,103}")
        chain_raw = entry[2]
        req(chain_raw isa Vector{Any} && length(chain_raw) >= 2, "Paley chain too short")
        req(is_prime_int(p) && mod(p, 4) == 3, "Paley p is not a prime congruent to 3 mod 4")
        req(!(p in seen_p), "Duplicate Paley prime")
        push!(seen_p, p)
        chain = Int[parse_exact_int(x, "paley.elem") for x in chain_raw::Vector{Any}]
        req(length(Set(chain)) == length(chain), "Paley chain has duplicate residues")
        for x in chain
            req(0 <= x < p, "Paley chain residue out of range")
        end
        residues = Set{Int}(mod(x * x, p) for x in 1:(p - 1))
        for idx in 1:length(chain)
            x = chain[idx]
            for jdx in (idx + 1):length(chain)
                y = chain[jdx]
                req(mod(y - x, p) in residues, "Paley chain invalid forward difference")
            end
        end
        push!(out, (p, chain))
    end
    req(seen_p == ALLOWED_PALEY_PRIMES, "Unexpected Paley prime set")
    return out
end

function incoming_dag_bitset(points::Vector{Tuple{Vector{Int}, Vector{Int}}}, primes::Vector{Int}, sign::Int)::Matrix{UInt64}
    n = length(points)
    wcnt = cld(n, 64)
    rem_bits = n - (wcnt - 1) * 64
    last_mask = rem_bits == 64 ? typemax(UInt64) : (UInt64(1) << rem_bits) - UInt64(1)
    masks = fill(typemax(UInt64), wcnt, n)
    for i in 1:n
        masks[wcnt, i] = last_mask
    end

    for axis in 1:2
        p = primes[axis]
        words = Vector{Vector{Int}}(undef, n)
        for i in 1:n
            words[i] = axis == 1 ? points[i][1] : points[i][2]
        end
        prefixes = Dict{Vector{Int}, Vector{UInt64}}()
        for i in 1:n
            word = words[i]
            wi = ((i - 1) >> 6) + 1
            bi = UInt64(1) << ((i - 1) & 63)
            for j in 1:length(word)
                pref = word[1:j]
                vec = get(prefixes, pref, nothing)
                if vec === nothing
                    vec = zeros(UInt64, wcnt)
                    prefixes[pref] = vec
                end
                vec[wi] |= bi
            end
        end
        res_set = Set{Int}()
        for t in 1:(p - 1)
            push!(res_set, mod(sign * t * t, p))
        end
        residues = sort!(collect(res_set))

        grouped = Dict{Vector{Int}, Vector{UInt64}}()
        for word in words
            haskey(grouped, word) && continue
            gmask = copy(prefixes[word])
            L = length(word)
            buf = Int[]
            for j in 1:L
                resize!(buf, j)
                for k in 1:(j - 1)
                    buf[k] = word[k]
                end
                dj = word[j]
                for r in residues
                    buf[j] = mod(dj - r, p)
                    pv = get(prefixes, buf, nothing)
                    if pv !== nothing
                        @inbounds for w in 1:wcnt
                            gmask[w] |= pv[w]
                        end
                    end
                end
            end
            grouped[word] = gmask
        end

        for i in 1:n
            gm = grouped[words[i]]
            @inbounds for w in 1:wcnt
                masks[w, i] &= gm[w]
            end
        end
    end

    for i in 1:n
        wi = ((i - 1) >> 6) + 1
        bi = (i - 1) & 63
        masks[wi, i] ⊻= (UInt64(1) << bi)
        req((masks[wi, i] >> bi) == UInt64(0), "(5,43) topological order violation")
        for w in (wi + 1):wcnt
            req(masks[w, i] == UInt64(0), "(5,43) topological order violation (high word)")
        end
    end
    return masks
end

function earliest_starts_bitset(masks::Matrix{UInt64}, widths::Vector{BigInt})::Vector{BigInt}
    n = length(widths)
    starts = Vector{BigInt}(undef, n)
    end_vals = BigInt[]
    end_nodes = Int[]
    sizehint!(end_vals, n)
    sizehint!(end_nodes, n)
    for i in 1:n
        start = BigInt(0)
        for k in length(end_vals):-1:1
            j = end_nodes[k]
            wj = ((j - 1) >> 6) + 1
            bj = (j - 1) & 63
            if ((masks[wj, i] >> bj) & UInt64(1)) != UInt64(0)
                start = end_vals[k]
                break
            end
        end
        starts[i] = start
        ev = start + widths[i]
        pos = searchsortedlast(end_vals, ev) + 1
        insert!(end_vals, pos, ev)
        insert!(end_nodes, pos, i)
    end
    return starts
end

function verify_215_module(q215_obj::Any)::Vector{Rational{BigInt}}
    req(q215_obj isa Dict{String, Any}, "q215 must be object")
    q215 = q215_obj::Dict{String, Any}
    for k in ("primes", "points", "width_numerators", "retimed_grid")
        req(haskey(q215, k), "q215 missing '" * k * "'")
    end
    primes_raw = q215["primes"]
    req(primes_raw isa Vector{Any} && length(primes_raw) == 2, "q215.primes must have len 2")
    primes = Int[parse_exact_int(x, "q215.primes") for x in primes_raw::Vector{Any}]
    req(primes == [5, 43], "q215.primes must be [5, 43]")

    pts_raw = q215["points"]
    req(pts_raw isa Vector{Any} && length(pts_raw) == 4913, "q215.points must have 4913 nodes")
    n = 4913
    pts = Vector{Tuple{Vector{Int}, Vector{Int}}}(undef, n)
    seen_words = Set{Tuple{Vector{Int}, Vector{Int}}}()
    for (i, pt) in enumerate(pts_raw::Vector{Any})
        req(pt isa Vector{Any} && length(pt) == 2, "q215.points element malformed")
        req(pt[1] isa Vector{Any} && pt[2] isa Vector{Any}, "q215.points words must be arrays")
        w0 = Int[parse_exact_int(d, "pt0") for d in pt[1]::Vector{Any}]
        w1 = Int[parse_exact_int(d, "pt1") for d in pt[2]::Vector{Any}]
        # Strictly enforce 3-digit base-5 and base-43 words matching 215^3 modulus + pairwise distinctness (DEF-THETA-C4B-02)
        req(length(w0) == 3 && length(w1) == 3, "q215.points word length must be (3, 3) for modulus 215^3")
        for d in w0
            req(0 <= d < 5, "q215 digit out of [0, 4]")
        end
        for d in w1
            req(0 <= d < 43, "q215 digit out of [0, 42]")
        end
        pair = (w0, w1)
        req(!(pair in seen_words), "q215.points duplicate word pair under modulus 215^3")
        push!(seen_words, pair)
        pts[i] = pair
    end

    wn_raw = q215["width_numerators"]
    req(wn_raw isa Vector{Any} && length(wn_raw) == n, "q215.width_numerators bad len")
    widths = BigInt[parse_int_str(x, "q215.width") for x in wn_raw::Vector{Any}]
    for w in widths
        req(w > 0, "q215 nonpositive initial width")
    end

    inc = incoming_dag_bitset(pts, primes, 1)
    rev = incoming_dag_bitset(reverse(pts), primes, -1)
    edge_total = 0
    for x in inc
        edge_total += count_ones(x)
    end
    req(edge_total == 6031254, "Unexpected (5,43) edge count")

    wcnt = size(inc, 1)
    rem_bits = n - (wcnt - 1) * 64
    last_mask = rem_bits == 64 ? typemax(UInt64) : (UInt64(1) << rem_bits) - UInt64(1)

    len_val = BigInt(0)
    for step in 0:3
        left = earliest_starts_bitset(inc, widths)
        right = reverse(earliest_starts_bitset(rev, reverse(widths)))
        len_val = left[1] + widths[1]
        for i in 2:n
            v = left[i] + widths[i]
            if v > len_val
                len_val = v
            end
        end
        if step == 0
            req(len_val == BigInt(99999974386028), "Unexpected initial (5,43) length")
        end
        starts = BigInt[fld(left[i] + len_val - right[i] - widths[i], BigInt(2)) for i in 1:n]
        ends = fill(len_val, n)
        pending = fill(typemax(UInt64), wcnt)
        pending[wcnt] = last_mask
        perm = sortperm(starts; alg=MergeSort)
        for j in perm
            sj = starts[j]
            for w in 1:wcnt
                preds = inc[w, j] & pending[w]
                if preds != UInt64(0)
                    pending[w] ⊻= preds
                    while preds != UInt64(0)
                        tz = trailing_zeros(preds)
                        idx = ((w - 1) << 6) + tz + 1
                        ends[idx] = sj
                        preds &= (preds - UInt64(1))
                    end
                end
            end
        end
        new_w = BigInt[ends[i] - starts[i] for i in 1:n]
        for i in 1:n
            req(new_w[i] >= widths[i] && widths[i] > 0, "(5,43) repack monotonicity failed")
        end
        widths = new_w
    end

    base_w = Rational{BigInt}[w // len_val for w in widths]
    span = int_lcm_list(BigInt[denominator(w) for w in base_w])
    i_widths = BigInt[numerator(w) * div(span, denominator(w)) for w in base_w]
    i_starts = earliest_starts_bitset(inc, i_widths)
    i_ends = BigInt[i_starts[i] + i_widths[i] for i in 1:n]
    max_end = i_ends[1]
    for e in i_ends
        if e > max_end
            max_end = e
        end
    end
    req(max_end <= span, "(5,43) actual span > input span")

    edge_set = Set{BigInt}([BigInt(0)])
    for s in i_starts
        push!(edge_set, s)
    end
    for e in i_ends
        push!(edge_set, e)
    end
    edges = sort!(collect(edge_set))
    index_map = Dict{BigInt, Int}()
    for (idx, e) in enumerate(edges)
        index_map[e] = idx
    end
    left_idx = Int[index_map[x] for x in i_starts]
    right_idx = Int[index_map[x] for x in i_ends]

    grid_raw = q215["retimed_grid"]
    req(grid_raw isa Vector{Any} && length(grid_raw) == length(edges), "Invalid (5,43) retiming grid length")
    igrid = BigInt[parse_int_str(x, "q215.retimed_grid") for x in grid_raw::Vector{Any}]
    precision = igrid[end]
    req(length(igrid) == 4858 && igrid[1] == 0 && precision == BigInt(10)^16, "Invalid (5,43) retiming grid endpoints")
    for idx in 1:(length(igrid) - 1)
        req(igrid[idx] <= igrid[idx + 1], "Non-monotone (5,43) retiming grid")
    end

    new_starts = BigInt[igrid[i] for i in left_idx]
    new_ends = BigInt[igrid[i] for i in right_idx]
    result = BigInt[new_ends[i] - new_starts[i] for i in 1:n]
    for rw in result
        req(rw > 0, "Nonpositive retimed (5,43) width")
    end

    # Exhaustive verification of ALL 6,031,254 directed precedence edges under retimed intervals
    unfinished = fill(typemax(UInt64), wcnt)
    unfinished[wcnt] = last_mask
    order = sortperm(new_ends; alg=MergeSort)
    j_order = sortperm(new_starts; alg=MergeSort)
    cursor = 1
    for j in j_order
        nsj = new_starts[j]
        while cursor <= n && new_ends[order[cursor]] <= nsj
            u = order[cursor]
            wu = ((u - 1) >> 6) + 1
            bu = (u - 1) & 63
            unfinished[wu] ⊻= (UInt64(1) << bu)
            cursor += 1
        end
        for w in 1:wcnt
            req((inc[w, j] & unfinished[w]) == UInt64(0), "(5,43) precedence edge violated")
        end
    end

    return Rational{BigInt}[w // precision for w in result]
end

function verify_chords_437_module(chords_obj::Any)::Vector{Tuple{Rational{BigInt}, Rational{BigInt}}}
    req(chords_obj isa Dict{String, Any}, "chords_437 must be object")
    chords = chords_obj::Dict{String, Any}
    for k in ("span", "expected_total_count", "rows")
        req(haskey(chords, k), "chords_437 missing '" * k * "'")
    end
    span = parse_int_str(chords["span"], "chords_437.span")
    req(span > 0, "chords_437.span <= 0")
    exp_cnt = parse_int_str(chords["expected_total_count"], "chords_437.expected_total_count")
    target_cnt = BigInt(3645) * BigInt(3645)
    req(exp_cnt == target_cnt, "chords_437.expected_total_count != 3645^2")
    raw_rows = chords["rows"]
    req(raw_rows isa Vector{Any} && !isempty(raw_rows), "chords_437.rows empty")

    weights = Dict{Rational{BigInt}, Rational{BigInt}}()
    total_count = BigInt(0)
    h_chords = Sha256Ctx()
    sha256_update_str!(h_chords, "C4B_CHORDS437_V1\nspan=" * string(span) * "\ncnt=" * string(exp_cnt) * "\n")
    for row in raw_rows::Vector{Any}
        req(row isa Vector{Any} && length(row) == 4, "chords_437.rows element bad len")
        low = parse_int_str(row[1], "chord.low")
        high = parse_int_str(row[2], "chord.high")
        cnt = parse_int_str(row[3], "chord.cnt")
        hw = parse_int_str(row[4], "chord.hw")
        req(low > 0 && low <= high && high <= span && cnt > 0, "Invalid chord row bounds")
        req(hw >= 0 && hw <= cnt * (high - low), "Invalid chord high_weight")
        sha256_update_str!(h_chords, string(low) * "," * string(high) * "," * string(cnt) * "," * string(hw) * "\n")
        a = low // span
        b = high // span
        right = high > low ? (hw // (high - low)) : (BigInt(0) // BigInt(1))
        left_w = (cnt // BigInt(1)) - right
        if left_w != 0
            weights[a] = get(weights, a, BigInt(0) // BigInt(1)) + left_w
        end
        if right != 0
            weights[b] = get(weights, b, BigInt(0) // BigInt(1)) + right
        end
        total_count += cnt
    end
    req(total_count == target_cnt, "Chord vertex count != 3645^2")
    got_sha = sha256_hexdigest!(h_chords)
    req(got_sha == PIN_CHORDS_437_SHA256, "chords_437 canonical SHA-256 pin mismatch: got " * got_sha)
    return Tuple{Rational{BigInt}, Rational{BigInt}}[(k, v) for (k, v) in weights]
end

function verify_binary_module(bin_obj::Any)::Tuple{Vector{Tuple{Int, BigInt, Rational{BigInt}, Rational{BigInt}}}, Int}
    req(bin_obj isa Dict{String, Any}, "binary must be object")
    bin = bin_obj::Dict{String, Any}
    for k in ("depth", "expected_edge_count", "span", "dfa_states", "leaves")
        req(haskey(bin, k), "binary missing '" * k * "'")
    end
    depth = parse_exact_int(bin["depth"], "binary.depth")
    req(1 <= depth <= 40, "binary.depth out of range")
    exp_edges = parse_exact_int(bin["expected_edge_count"], "binary.expected_edge_count")
    span = parse_int_str(bin["span"], "binary.span")
    req(span > 0, "binary.span <= 0")
    states_any = bin["dfa_states"]
    req(states_any isa Vector{Any} && length(states_any) >= 2, "binary.dfa_states invalid")
    states = states_any::Vector{Any}

    function dfa_present_indices(st_any::Any)::Vector{Int}
        req(st_any isa Dict{String, Any}, "DFA state must be object")
        st = st_any::Dict{String, Any}
        req(haskey(st, "windows") && haskey(st, "branches"), "DFA state malformed")
        w = st["windows"]
        req(w isa Vector{Any} && length(w) == 5, "DFA windows bad len")
        a = parse_exact_int(w[1], "dfa.win")
        _b = parse_exact_int(w[2], "dfa.win")
        c = parse_exact_int(w[3], "dfa.win")
        _d = parse_exact_int(w[4], "dfa.win")
        q = parse_exact_int(w[5], "dfa.win")
        req(q > 0, "DFA window denom <= 0")
        pres = Int[]
        if a >= 0
            push!(pres, 0)
        end
        if c >= 0
            push!(pres, 1)
        end
        return pres
    end

    function original_words(d_lim::Int)
        stops = Set{Tuple{Int, BigInt}}()
        rem_counts = Dict{Int, Int}()
        function walk(j::Int, k::Int, u::BigInt, v::BigInt)
            req(0 <= j < length(states), "DFA child index out of range")
            st_any = states[j + 1]
            pres = dfa_present_indices(st_any)
            st = st_any::Dict{String, Any}
            brs_any = st["branches"]
            req(brs_any isa Vector{Any}, "DFA branches must be list")
            brs = brs_any::Vector{Any}
            if length(pres) == 1
                req(!isempty(brs), "DFA stop branches empty")
                r_set = Set{Int}()
                for br_any in brs
                    req(br_any isa Dict{String, Any}, "DFA stop branch malformed")
                    br = br_any::Dict{String, Any}
                    req(haskey(br, "r") && haskey(br, "child"), "DFA stop branch missing key")
                    push!(r_set, parse_exact_int(br["r"], "br.r"))
                    req(parse_exact_int(br["child"], "br.child") == 1, "Binary stop branch child != 1")
                end
                p0 = pres[1]
                req(r_set == Set{Int}([p0, p0 + 2]), "Binary state branch parity mismatch")
                mod_k = BigInt(2) * (BigInt(4) ^ k)
                push!(stops, (k, mod(u + v * BigInt(p0), mod_k)))
            elseif k == d_lim
                rem_counts[j] = get(rem_counts, j, 0) + 1
            else
                for br_any in brs
                    req(br_any isa Dict{String, Any}, "DFA branch malformed")
                    br = br_any::Dict{String, Any}
                    req(haskey(br, "child") && haskey(br, "r") && haskey(br, "swap") && haskey(br, "reflect"), "DFA branch missing key")
                    ch = parse_exact_int(br["child"], "br.child")
                    r_v = parse_exact_int(br["r"], "br.r")
                    sw = parse_exact_int(br["swap"], "br.swap")
                    rf = parse_exact_int(br["reflect"], "br.reflect")
                    req(sw == 0 || sw == 1, "br.swap must be 0 or 1")
                    req(rf == 0 || rf == 1, "br.reflect must be 0 or 1")
                    walk(ch, k + 1, u + v * BigInt(r_v + 4 * sw), v * BigInt(4 * (1 - 2 * rf)))
                end
            end
        end
        walk(1, 0, BigInt(0), BigInt(1))
        return stops, rem_counts
    end

    known, remaining = original_words(depth)
    known1, remaining1 = original_words(depth + 1)
    req(remaining == remaining1 && length(known1) > length(known), "Binary DFA dictionary completeness/stationarity failed")

    raw_leaves = bin["leaves"]
    req(raw_leaves isa Vector{Any} && length(raw_leaves) == length(known), "Binary leaf count mismatch")
    leaves = Tuple{Int, BigInt, BigInt, BigInt}[]
    actual = Set{Tuple{Int, BigInt}}()
    for lv_any in raw_leaves::Vector{Any}
        req(lv_any isa Vector{Any} && length(lv_any) == 4, "binary.leaves element bad len")
        lv = lv_any::Vector{Any}
        k = parse_exact_int(lv[1], "leaf.k")
        r = parse_int_str(lv[2], "leaf.r")
        s_i = parse_int_str(lv[3], "leaf.start")
        w_i = parse_int_str(lv[4], "leaf.width")
        req(1 <= k <= depth, "Leaf k out of [1, depth]")
        req(r >= 0 && r < BigInt(2) * (BigInt(4) ^ k), "Leaf r out of range")
        req(s_i >= 0 && w_i > 0 && s_i + w_i <= span, "Leaf interval out of [0, span]")
        push!(actual, (k, r))
        push!(leaves, (k, r, s_i, w_i))
    end
    req(length(actual) == length(leaves) && actual == known, "Binary leaf set != DFA stopping words")

    # Sort by endpoint s_i + w_i and exhaustively check ALL ordered pairs!
    sort!(leaves; by = h -> h[3] + h[4], alg = MergeSort)
    pow4 = BigInt[BigInt(4) ^ m for m in 0:depth]
    edge_count = 0
    nl = length(leaves)
    for i in 1:nl
        k, r, t_i, w_i = leaves[i]
        end_i = t_i + w_i
        for j in 1:nl
            i == j && continue
            l, s, u_j, _v = leaves[j]
            m = k < l ? k : l
            p4 = pow4[m + 1]
            mod_m = BigInt(2) * p4
            delta = mod(s - r, mod_m)
            req(mod(delta, p4) != 0, "Binary leaf residue collision")
            val = trailing_zeros(delta)
            if (val & 1) == 0 && mod(delta >> val, BigInt(8)) == 1
                req(end_i <= u_j && i < j, "Binary 2-adic precedence failed")
                edge_count += 1
            end
        end
    end
    req(edge_count == exp_edges, "Binary edge count mismatch")
    out_leaves = Tuple{Int, BigInt, Rational{BigInt}, Rational{BigInt}}[
        (k, r, s_i // span, w_i // span) for (k, r, s_i, w_i) in leaves
    ]
    return out_leaves, edge_count
end

# ---------------------------------------------------------------------------
# Main Certificate Verification
# ---------------------------------------------------------------------------
struct PrecompModules
    chains::Vector{Tuple{Int, Vector{Int}}}
    widths_215::Vector{Rational{BigInt}}
    chord_weights::Vector{Tuple{Rational{BigInt}, Rational{BigInt}}}
    leaves_bin::Vector{Tuple{Int, BigInt, Rational{BigInt}, Rational{BigInt}}}
    bin_edges::Int
end

function verify_cert_dict(cert::Dict{String, Any}, precomp::Union{Nothing, PrecompModules}=nothing, lp_cache::Union{Nothing, LPCache}=nothing)
    for k in ("schema", "claimed_bound_exact", "budget_den", "budgets_num",
              "prime_chains", "q215", "chords_437", "binary")
        req(haskey(cert, k), "Missing required top-level key '" * k * "'")
    end
    req(cert["schema"] == "teorth_c4b_lb_depth32_v1", "Unexpected schema")

    alpha = parse_exact_rat(cert["claimed_bound_exact"], "claimed_bound_exact")
    req((BigInt(1) // BigInt(2)) < alpha && alpha < (BigInt(1) // BigInt(1)), "alpha must lie in (1/2, 1)")
    # EXPLICIT LIVE SOTA GATE: strictly beat [Tir2026-4b] = 303230586217/400000000000
    req(alpha > LIVE_SOTA, "Live SOTA gate failed: alpha <= LIVE_SOTA")

    den = parse_int_str(cert["budget_den"], "budget_den")
    req(den > 0, "budget_den <= 0")
    raw_b_any = cert["budgets_num"]
    req(raw_b_any isa Dict{String, Any}, "budgets_num must be object")
    raw_b = raw_b_any::Dict{String, Any}
    expected_keys = Set{String}(["3", "7", "11", "31", "59", "103", "5,43", "19,23", "binary"])
    req(Set{String}(keys(raw_b)) == expected_keys, "budgets_num keys mismatch")
    budgets = Dict{String, Rational{BigInt}}()
    for bk in expected_keys
        bn = parse_int_str(raw_b[bk], "budgets_num[" * bk * "]")
        req(bn > 0, "Nonpositive budget for " * bk)
        budgets[bk] = bn // den
    end

    mods = if precomp === nothing
        chains = verify_paley_chains(cert["prime_chains"])
        widths_215 = verify_215_module(cert["q215"])
        chord_weights = verify_chords_437_module(cert["chords_437"])
        leaves_bin, bin_edges = verify_binary_module(cert["binary"])
        PrecompModules(chains, widths_215, chord_weights, leaves_bin, bin_edges)
    else
        precomp
    end

    lpc = lp_cache === nothing ? make_lp_cache() : lp_cache

    c = BigInt(2) * alpha - BigInt(1)
    req(c > 0, "c = 2*alpha - 1 <= 0")

    # 1. Six Paley prime chains
    for (p, chain) in mods.chains
        f_p = budgets[string(p)]
        req(f_p < 1, "Paley budget >= 1")
        lhs = log_bounds(lpc, BigInt(length(chain)) // BigInt(1))[1]
        target = c * log_bounds(lpc, BigInt(p) // BigInt(1))[2]
        req((BigInt(1) - f_p) * lhs > target, "Paley chain budget inequality failed")
    end

    # 2. (5, 43) composite schedule
    f_215 = budgets["5,43"]
    req(f_215 < 1, "f_215 >= 1")
    sum_215 = BigInt(0)
    for w in mods.widths_215
        sum_215 += power_lower(lpc, w, f_215)
    end
    mom_215 = sum_215 // SCALE
    req(log_bounds(lpc, mom_215)[1] > c * log_bounds(lpc, (BigInt(215)^3) // BigInt(1))[2], "(5,43) moment budget failed")

    # 3. (19, 23) doubled interleaved chord schedule
    f_437 = budgets["19,23"]
    req(f_437 < 1, "f_437 >= 1")
    acc_437 = BigInt(0)
    for (pt_w, mult_w) in mods.chord_weights
        prod = mult_w * power_lower(lpc, pt_w, f_437)
        acc_437 += fld(numerator(prod), denominator(prod))
    end
    mom_437 = acc_437 // SCALE
    base_437 = (BigInt(19)^3 * BigInt(23)^2)^2
    req(log_bounds(lpc, mom_437)[1] > c * log_bounds(lpc, base_437 // BigInt(1))[2], "(19,23) moment budget failed")

    # 4. Binary depth-32 first-return dictionary
    f_bin = budgets["binary"]
    req(f_bin < 1, "f_bin >= 1")
    base_4 = power_lower(lpc, BigInt(1) // BigInt(4), alpha) // SCALE
    val_bin = BigInt(0) // BigInt(1)
    f_bin_32 = f_bin * (BigInt(1) // BigInt(32))
    for (k, _, _, w) in mods.leaves_bin
        pw32 = (power_lower(lpc, w, f_bin_32) // SCALE) ^ 32
        val_bin += BigInt(2) * (base_4 ^ (k + 1)) * pw32
    end
    req(val_bin > 1, "Binary return moment <= 1")

    # 5. Strict budget sum > alpha
    b_sum = BigInt(0) // BigInt(1)
    for v in values(budgets)
        b_sum += v
    end
    surplus = b_sum - alpha
    req(surplus > 0, "Budget sum <= alpha")

    return (
        alpha = alpha,
        surplus = surplus,
        bin_leaves = length(mods.leaves_bin),
        bin_edges = mods.bin_edges,
        val_bin = val_bin,
        precomp = mods,
        lp_cache = lpc,
    )
end

function fmt_rat(r::Rational{BigInt})::String
    return string(numerator(r)) * "/" * string(denominator(r))
end

function rat_to_dec(r::Rational{BigInt}, digits::Int)::String
    sc = BigInt(10)^digits
    v = fld(numerator(r) * sc, denominator(r))
    s = string(v)
    if length(s) <= digits
        s = repeat("0", digits - length(s) + 1) * s
    end
    cut = length(s) - digits
    return s[1:cut] * "." * s[(cut + 1):end]
end

# ---------------------------------------------------------------------------
# 14 Built-In Adversarial Negative Controls
# ---------------------------------------------------------------------------
function run_negative_controls(base_cert::Dict{String, Any}, precomp::PrecompModules, lp_cache::LPCache)::Int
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
        throw(CertRejectError("Negative control " * name * " unexpectedly PASSED!"))
    end

    # Parser controls (NC01..NC03)
    expect_reject("NC01_float_literal", () -> parse_strict_json("{\"alpha\": 0.758}"))
    expect_reject("NC02_dup_key", () -> parse_strict_json("{\"a\": {\"x\": 1, \"x\": 2}}"))
    expect_reject("NC03_invalid_unicode", () -> parse_strict_json("{\"a\": \"\\uZZZZ\"}"))

    function mut_budget(fn::Function)
        c = copy(base_cert)
        c["budgets_num"] = copy(base_cert["budgets_num"]::Dict{String, Any})
        fn(c)
        verify_cert_dict(c, precomp, lp_cache)
    end

    expect_reject("NC04_sota_equal", () -> mut_budget(c -> (c["claimed_bound_exact"] = fmt_rat(LIVE_SOTA))))
    expect_reject("NC05_alpha_above_sum", () -> mut_budget(c -> (c["claimed_bound_exact"] = "7580764656/10000000000")))
    expect_reject("NC06_paley3_budget_fail", () -> mut_budget(c -> begin
        bn = c["budgets_num"]::Dict{String, Any}
        bn["3"] = string(parse(BigInt, bn["3"]::String) + BigInt(10000))
    end))
    expect_reject("NC07_215_budget_fail", () -> mut_budget(c -> begin
        bn = c["budgets_num"]::Dict{String, Any}
        bn["5,43"] = string(parse(BigInt, bn["5,43"]::String) + BigInt(10000))
    end))
    expect_reject("NC08_437_budget_fail", () -> mut_budget(c -> begin
        bn = c["budgets_num"]::Dict{String, Any}
        bn["19,23"] = string(parse(BigInt, bn["19,23"]::String) + BigInt(10000))
    end))
    expect_reject("NC09_binary_budget_fail", () -> mut_budget(c -> begin
        bn = c["budgets_num"]::Dict{String, Any}
        bn["binary"] = string(parse(BigInt, bn["binary"]::String) + BigInt(10000))
    end))
    expect_reject("NC10_nonpos_budget", () -> mut_budget(c -> begin
        bn = c["budgets_num"]::Dict{String, Any}
        bn["103"] = "0"
    end))
    expect_reject("NC11_paley_qnr_fail", () -> begin
        ch = deepcopy(base_cert["prime_chains"])
        ch[2][2][2] = BigInt(3) # 3 - 0 = 3 is QNR mod 7!
        verify_paley_chains(ch)
    end)
    expect_reject("NC12_chord_count_fail", () -> begin
        co = copy(base_cert["chords_437"]::Dict{String, Any})
        rows = co["rows"]::Vector{Any}
        co["rows"] = rows[1:(end - 1)]
        verify_chords_437_module(co)
    end)
    expect_reject("NC13_binary_precedence_fail", () -> begin
        bo = copy(base_cert["binary"]::Dict{String, Any})
        lvs = deepcopy(bo["leaves"]::Vector{Any})
        sp = parse(BigInt, bo["span"]::String)
        w0 = parse(BigInt, lvs[1][4]::String)
        lvs[1][3] = string(sp - w0)
        bo["leaves"] = lvs
        verify_binary_module(bo)
    end)
    expect_reject("NC14_binary_completeness_fail", () -> begin
        bo = copy(base_cert["binary"]::Dict{String, Any})
        lvs = bo["leaves"]::Vector{Any}
        bo["leaves"] = lvs[1:(end - 1)]
        verify_binary_module(bo)
    end)
    expect_reject("NC15_forged_chords437_pin", () -> begin
        co = Dict{String, Any}(
            "span" => "10",
            "expected_total_count" => string(3645 * 3645),
            "rows" => Any[Any["10", "10", string(3645 * 3645), "0"]],
        )
        verify_chords_437_module(co)
    end)
    expect_reject("NC16_q215_word_len4", () -> begin
        qo = copy(base_cert["q215"]::Dict{String, Any})
        pts = copy(qo["points"]::Vector{Any})
        p0 = deepcopy(pts[1])
        push!(p0[1], BigInt(0)); push!(p0[2], BigInt(0))
        pts[1] = p0
        qo["points"] = pts
        verify_215_module(qo)
    end)
    expect_reject("NC17_paley_int64_prime_whitelist", () -> begin
        ch = deepcopy(base_cert["prime_chains"])
        ch[6] = Any[BigInt(9223372036854775783), Any[BigInt(0), BigInt(1)]]
        verify_paley_chains(ch)
    end)
    expect_reject("NC18_non_ascii_digits", () -> parse_int_str("\u0661\u0662", "nc18"))

    return passed
end

function main()
    t0 = time_ns()
    default_cert = joinpath(dirname(abspath(@__FILE__)), "c4b_lb_cert.json")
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
        req(isvalid(String, raw_bytes), "Invalid UTF-8 in certificate")
        raw_text = String(raw_bytes)
        cert = parse_strict_json(raw_text)
        res = verify_cert_dict(cert)
        nc_count = skip_nc ? 0 : run_negative_controls(cert, res.precomp, res.lp_cache)
        dt_ms = div(time_ns() - t0, UInt64(1000000))
        println("CLAIMED_ALPHA_EXACT=", fmt_rat(res.alpha))
        println("CLAIMED_ALPHA_DECIMAL=", rat_to_dec(res.alpha, 14))
        println("BUDGET_SURPLUS_EXACT=", fmt_rat(res.surplus))
        println("BINARY_DEPTH32_LEAVES=", res.bin_leaves)
        println("BINARY_DEPTH32_EDGES=", res.bin_edges)
        println("BINARY_MOMENT_DECIMAL=", rat_to_dec(res.val_bin, 14))
        println("LIVE_SOTA_BEATEN=", fmt_rat(LIVE_SOTA))
        println("BUILTIN_NCS_REJECTED=", nc_count, "/18")
        println("ELAPSED_MS=", dt_ms)
        println("VERIFIED: C_4b_LB PASS")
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
