#!/usr/bin/env julia
# Independent zero-float verifier (Engine 2: pure Base Julia, 0 using/import) for WR #83 (C_9a LB).
# Certifies C_9a = Theta(C_7) > 3258849408999999/1000000000000000 = 3.258849408999999
#   > 1629424703634283069/500000000000000000 = 3.258849407268566138 (PR #1101)
#   > 3258849407268554/1000000000000000 = 3.258849407268554 (PR #1088)
#   > 3258840854198368095938177042064/10^30 ([AH2026C7b], live main).
# 100% UNCONDITIONAL self-contained combinatorial verification from first principles.
# Zero floats, zero BigFloat, zero @assert, zero using/import.

const MAX_JSON_DEPTH = 128
const MAX_INT_DIGITS = 2000
const MAX_RAT_LEN = 4096
const PINNED_SOTA_SHA256 = "46783fb962c7350ab73e4034e28c1f609ca2c32590bd212f116658774e350091"

const LABELS = ('B', 'N', 'A', 'D', 'O', 'H', 'V')
const BASE_EDGE_PAIRS = ("BO", "BH", "BV", "NA", "ND", "NO", "NH", "NV", "AD", "AH", "DV")
const BASE_EDGE_SET = let s = Set{Tuple{Char, Char}}()
    for e in BASE_EDGE_PAIRS
        a, b = e[1], e[2]
        push!(s, (a, b))
        push!(s, (b, a))
    end
    s
end

const STRIDES = (1, 7, 49, 343, 2401)
const LIMIT = 7^5
const UNIVERSE = (BigInt(1) << LIMIT) - BigInt(1)
const LOW_MASKS = Dict{Int, BigInt}(
    s => div(UNIVERSE, (BigInt(1) << (7 * s)) - BigInt(1)) * ((BigInt(1) << s) - BigInt(1))
    for s in STRIDES
)

const FLIP_NODE = Dict{Char, Char}(
    'B' => 'B', 'N' => 'N', 'A' => 'D', 'D' => 'A', 'O' => 'O',
    'H' => 'V', 'V' => 'H', 'X' => 'Y', 'Y' => 'X'
)
const FIXED_RULES = Dict{Char, Vector{Tuple{Char, Char}}}(
    'B' => [('B', 'B'), ('H', 'D'), ('V', 'A'), ('D', 'V'), ('A', 'H')],
    'O' => [('O', 'N'), ('N', 'O')],
    'H' => [('H', 'N'), ('N', 'V')],
    'V' => [('V', 'N'), ('N', 'H')]
)
const SLOT_WIDTHS = (35, 65, 50)

const FRAME_LETTERS = ('B', 'N', 'A', 'D', 'H', 'V', 'Z', 'W', 'F', 'X', 'Y')
const FRAME_FLIP = Dict{Char, Char}(
    'B' => 'B', 'N' => 'N', 'A' => 'D', 'D' => 'A', 'H' => 'V',
    'V' => 'H', 'Z' => 'W', 'W' => 'Z', 'F' => 'F', 'X' => 'Y', 'Y' => 'X'
)
const FRAME_INDICES = (1, 2, 3, 4, 6, 7, 8, 2, 8)  # 1-based indices into 8-element base library
const FRAME_EDGE_PAIRS = ("BH", "BV", "NA", "ND", "NH", "NV", "AD", "AH", "DV",
                          "ZA", "ZD", "ZH", "WA", "WD", "WV", "FA", "FD", "XA", "XV", "YD", "YH")
const FRAME_EDGES = let s = Set{Tuple{Char, Char}}()
    for e in FRAME_EDGE_PAIRS
        a, b = e[1], e[2]
        push!(s, (a, b))
        push!(s, (b, a))
    end
    s
end
const FRAME_RULE = Dict{Char, Vector{String}}(
    'B' => ["BB", "HD", "VA", "DV", "AH"],
    'A' => ["AF", "FD"],
    'D' => ["DF", "FA"],
    'H' => ["HW", "WV"],
    'V' => ["VZ", "ZH"],
    'N' => ["NN", "AA", "AD", "DA", "DD"],
    'Z' => ["ZW", "AA", "AD", "DA", "DD"],
    'W' => ["WZ", "AA", "AD", "DA", "DD"],
    'F' => ["FF", "AA", "AD", "DA", "DD"],
    'X' => ["XZ", "AD", "DD", "*A"],
    'Y' => ["YW", "AA", "DA", "*D"]
)
const FRAME_WORDS = Dict{Int, Vector{String}}(
    2 => ["BB", "HD", "VA", "DV", "AH", "HN", "NV"],
    3 => ["AHB", "AZH", "BAV", "BBB", "BDH", "HXX", "VAX", "VBA", "VHV", "XHA", "XVX", "XZV"],
    4 => ["AHBB", "AVVA", "AXBH", "AXHX", "BABH", "BAHX", "BBBB", "BBHA", "DVBB", "DVHA",
          "HAAV", "HADH", "HVVX", "HXDB", "HXNX", "NVAB", "NVNA", "VADB", "VANX", "VBAB",
          "VBZA", "VVNV", "VXHV", "XXDH", "XXVX", "XXYV", "ZHDB", "ZHNX", "ZVVV"]
)
const GRID = BigInt(10)^45

struct VerificationError <: Exception
    msg::String
end

fail(msg::String) = throw(VerificationError(msg))
require(cond::Bool, msg::String) = cond ? nothing : fail(msg)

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
    require(sha256_str("") == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "SHA-256 NIST vector 1 failed")
    require(sha256_str("abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", "SHA-256 NIST vector 2 failed")
    require(sha256_str("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") ==
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1", "SHA-256 NIST vector 3 failed")
end

# ---------------------------------------------------------------------------
# Strict Zero-Float RFC-8259 JSON Parser (pure Base Julia)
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
        if p.i + 3 <= p.n && p.bytes[p.i+1] == 0x72 && p.bytes[p.i+2] == 0x75 && p.bytes[p.i+3] == 0x65
            p.i += 4
            return true
        end
        fail("JSON invalid literal")
    elseif b == 0x66
        if p.i + 4 <= p.n && p.bytes[p.i+1] == 0x61 && p.bytes[p.i+2] == 0x6c && p.bytes[p.i+3] == 0x73 && p.bytes[p.i+4] == 0x65
            p.i += 5
            return false
        end
        fail("JSON invalid literal")
    elseif b == 0x6e
        if p.i + 3 <= p.n && p.bytes[p.i+1] == 0x75 && p.bytes[p.i+2] == 0x6c && p.bytes[p.i+3] == 0x6c
            p.i += 4
            return nothing
        end
        fail("JSON invalid literal")
    elseif b == 0x2d || (0x30 <= b <= 0x39)
        return parse_integer!(p)
    else
        fail("JSON unexpected character")
    end
end

function strict_json_loads(bytes::Vector{UInt8})::Any
    s_chk = String(copy(bytes))
    if !isvalid(s_chk)
        fail("invalid UTF-8 input")
    end
    p = StrictJsonParser(bytes, length(bytes), 1)
    skip_ws!(p)
    val = parse_value!(p, 0)
    skip_ws!(p)
    if p.i <= p.n
        fail("JSON trailing data")
    end
    return val
end

strict_json_loads_str(s::String)::Any = strict_json_loads(Vector{UInt8}(codeunits(s)))

function canonical_json_str(obj)::String
    if obj isa Dict
        ks = sort(collect(keys(obj)))
        io = IOBuffer()
        write(io, '{')
        for (idx, k) in enumerate(ks)
            if idx > 1
                write(io, ',')
            end
            write(io, canonical_json_str(k))
            write(io, ':')
            write(io, canonical_json_str(obj[k]))
        end
        write(io, '}')
        return String(take!(io))
    elseif obj isa Vector
        io = IOBuffer()
        write(io, '[')
        for (idx, x) in enumerate(obj)
            if idx > 1
                write(io, ',')
            end
            write(io, canonical_json_str(x))
        end
        write(io, ']')
        return String(take!(io))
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
                write(io, "\\u")
                write(io, lpad(string(o, base=16), 4, '0'))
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

function get_req(obj, key::String, ctx::String)
    if !(obj isa Dict)
        fail(ctx * ": expected JSON object")
    end
    if !haskey(obj, key)
        fail(ctx * ": missing required key " * key)
    end
    return obj[key]
end

function parse_bounded_int(val, lo::Int, hi::Int, label::String)::Int
    if (val isa Bool) || !(val isa Integer)
        fail(label * ": expected raw JSON integer")
    end
    bv = BigInt(val)
    if bv < BigInt(lo) || bv > BigInt(hi)
        fail(label * ": integer out of bounds")
    end
    return Int(bv)
end

function parse_strict_uint_str(s, label::String, allow_zero::Bool)::BigInt
    if !(s isa String)
        fail(label * ": expected unsigned integer string")
    end
    cu = codeunits(s)
    n = length(cu)
    if n == 0 || n > MAX_INT_DIGITS
        fail(label * ": invalid digit length")
    end
    for i in 1:n
        b = cu[i]
        if !(0x30 <= b <= 0x39)
            fail(label * ": non-ASCII or non-digit characters")
        end
    end
    if n > 1 && cu[1] == 0x30
        fail(label * ": leading zero forbidden")
    end
    v = parse(BigInt, s)
    if !allow_zero && v == 0
        fail(label * ": zero forbidden")
    end
    return v
end

function parse_rat(val, label::String)::Rational{BigInt}
    if !(val isa String)
        fail(label * ": expected exact rational string 'p/q'")
    end
    if ncodeunits(val) == 0 || ncodeunits(val) > MAX_RAT_LEN
        fail(label * ": rational string length out of bounds")
    end
    parts = split(val, "/")
    if length(parts) != 2
        fail(label * ": malformed rational string")
    end
    num_s = String(parts[1])
    den_s = String(parts[2])
    neg = false
    if startswith(num_s, "-")
        neg = true
        num_s = num_s[2:end]
    end
    num = parse_strict_uint_str(num_s, label * ".num", !neg)
    den = parse_strict_uint_str(den_s, label * ".den", false)
    return (neg ? -num : num) // den
end

function format_decimal_trunc(r::Rational{BigInt}, digits::Int)::String
    neg = r < 0
    ar = neg ? -r : r
    scale = BigInt(10)^digits
    scaled = fld(numerator(ar) * scale, denominator(ar))
    ip = fld(scaled, scale)
    fp = scaled - ip * scale
    return (neg ? "-" : "") * string(ip) * "." * lpad(string(fp), digits, '0')
end

# ---------------------------------------------------------------------------
# Fast UInt64 Word-Packed Bitset for Conflict Indexing (zero BigInt loop overhead)
# ---------------------------------------------------------------------------
function make_word_mask(n::Int)::Vector{UInt64}
    nw = cld(n, 64)
    return zeros(UInt64, nw)
end

@inline function set_bit!(v::Vector{UInt64}, idx0::Int)
    w = (idx0 >>> 6) + 1
    b = idx0 & 63
    v[w] |= (UInt64(1) << b)
end

@inline function or_words!(dst::Vector{UInt64}, src::Vector{UInt64})
    @inbounds for k in eachindex(dst)
        dst[k] |= src[k]
    end
end

@inline function and_words!(dst::Vector{UInt64}, src::Vector{UInt64})::Bool
    nz = false
    @inbounds for k in eachindex(dst)
        x = dst[k] & src[k]
        dst[k] = x
        if x != UInt64(0)
            nz = true
        end
    end
    return nz
end

function full_word_mask(n::Int)::Vector{UInt64}
    nw = cld(n, 64)
    v = fill(~UInt64(0), nw)
    rem = n & 63
    if rem != 0
        v[nw] = (UInt64(1) << rem) - UInt64(1)
    end
    return v
end

function check_separated_rows(rows::Vector{T}, separates::Function, label::String) where {T}
    n = length(rows)
    require(n > 0, label * ": empty row family")
    w = length(rows[1])
    nw = cld(n, 64)
    cols = [Dict{Any, Vector{UInt64}}() for _ in 1:w]
    for (i, row) in enumerate(rows)
        require(length(row) == w, label * ": inconsistent row width")
        idx0 = i - 1
        for j in 1:w
            x = row[j]
            m = get!(cols[j], x) do
                zeros(UInt64, nw)
            end
            set_bit!(m, idx0)
        end
    end
    at_cache = [Dict{Any, Vector{UInt64}}() for _ in 1:w]
    function get_at(j::Int, x)
        d = at_cache[j]
        if haskey(d, x)
            return d[x]
        end
        m = zeros(UInt64, nw)
        for (y, ymask) in cols[j]
            if !separates(x, y)
                or_words!(m, ymask)
            end
        end
        d[x] = m
        return m
    end
    full_m = full_word_mask(n)
    buf = Vector{UInt64}(undef, nw)
    for (i, row) in enumerate(rows)
        copyto!(buf, full_m)
        for j in 1:w
            if !and_words!(buf, get_at(j, row[j]))
                break
            end
        end
        idx0 = i - 1
        ew = (idx0 >>> 6) + 1
        eb = UInt64(1) << (idx0 & 63)
        ok = true
        @inbounds for k in 1:nw
            want = (k == ew) ? eb : UInt64(0)
            if buf[k] != want
                ok = false
                break
            end
        end
        if !ok
            fail(label * ": separation conflict in row " * string(idx0))
        end
    end
end

# ---------------------------------------------------------------------------
# Combinatorial C_7^{box 5}, 10D fiber, side-book, frame, rectangle, anchor checks
# ---------------------------------------------------------------------------
function plus_bits(bits::BigInt, step::Int)::BigInt
    end_m = LOW_MASKS[step] << (6 * step)
    not_end = xor(UNIVERSE, end_m)
    return ((bits & end_m) >> (6 * step)) | ((bits & not_end) << step)
end

function closed_bits(bits::BigInt)::BigInt
    for s in STRIDES
        start_m = LOW_MASKS[s]
        not_start = xor(UNIVERSE, start_m)
        minus = ((bits & start_m) << (6 * s)) | ((bits & not_start) >> s)
        bits |= plus_bits(bits, s) | minus
    end
    return bits
end

@inline bit_test(bits::BigInt, pos::Int)::Bool = ((bits >> pos) & BigInt(1)) != 0

function check_independent_5d(points, label::String)::BigInt
    require(points isa Vector, label * ": expected point list")
    bits = BigInt(0)
    for x in points
        xi = parse_bounded_int(x, 0, LIMIT - 1, label * ".pt")
        require(!bit_test(bits, xi), label * ": repeated 5D point")
        bits |= (BigInt(1) << xi)
    end
    box = bits
    for s in STRIDES
        other = plus_bits(box, s)
        require((box & other) == 0, label * ": overlapping binary cubes in C_7^5")
        box |= other
    end
    return bits
end

function transform_5d(x::Int, width::Int)::Int
    a = x % 7
    b = div(x, 7) % 7
    c = div(x, 49) % 7
    d = div(x, 343) % 7
    e = div(x, 2401) % 7
    if width == 2
        y0, y1, y2, y3, y4 = mod(2 - b, 7), d, a, mod(2 - c, 7), e
    else
        y0, y1, y2, y3, y4 = a, mod(2 - c, 7), e, b, mod(2 - d, 7)
    end
    return y0 + 7 * y1 + 49 * y2 + 343 * y3 + 2401 * y4
end

function parity_profile(points::Vector{Int}, even_bits::BigInt, odd_bits::BigInt)::NTuple{4, Int}
    h0 = 0; h1 = 0; h2 = 0; h3 = 0
    for p in points
        x = transform_5d(p, 3)
        c = (bit_test(even_bits, x) ? 1 : 0) + (bit_test(odd_bits, x) ? 2 : 0)
        if c == 0; h0 += 1
        elseif c == 1; h1 += 1
        elseif c == 2; h2 += 1
        else; h3 += 1
        end
    end
    n = length(points)
    return (n, n - h0, h1 + h2, h1 - h2)
end

struct Counting
    q::BigInt
    d::BigInt
    free_cache::Dict{Int, BigInt}
    d_cache::Dict{Int, BigInt}
end

Counting(q::BigInt, d::BigInt) = Counting(q, d, Dict{Int, BigInt}(), Dict{Int, BigInt}())

function free_wt(c::Counting, width::Int)::BigInt
    return get!(c.free_cache, width) do
        c.q^width
    end
end

function pow_d(c::Counting, fixed::Int)::BigInt
    return get!(c.d_cache, fixed) do
        c.d^fixed
    end
end

count_wt(c::Counting, sz::Integer, fixed::Int, free_w::Int = 0)::BigInt =
    BigInt(sz) * pow_d(c, fixed) * free_wt(c, free_w)

function verify_base_and_10d(seed, exchanges, count::Counting)
    ph = get_req(seed, "PH", "bpz_seed")
    pv = get_req(seed, "PV", "bpz_seed")
    i0 = get_req(seed, "I0", "bpz_seed")
    x_list = get_req(seed, "X", "bpz_seed")
    priv = get_req(seed, "private_pairs", "bpz_seed")
    require((i0 isa Vector) && (x_list isa Vector) && (priv isa Vector), "bpz_seed lists")

    h_bits = check_independent_5d(ph, "bpz.PH")
    v_bits = check_independent_5d(pv, "bpz.PV")
    h_ball = closed_bits(h_bits)
    v_ball = closed_bits(v_bits)

    o_list = Int[]
    for pair in priv
        require((pair isa Vector) && length(pair) == 2, "bpz.private_pairs item")
        push!(o_list, parse_bounded_int(pair[1], 0, LIMIT - 1, "bpz.private_pairs.0"))
        parse_bounded_int(pair[2], 0, LIMIT - 1, "bpz.private_pairs.1")
    end
    i0_ints = [parse_bounded_int(p, 0, LIMIT - 1, "bpz.I0") for p in i0]
    x_ints = [parse_bounded_int(p, 0, LIMIT - 1, "bpz.X") for p in x_list]
    h_ints = [parse_bounded_int(p, 0, LIMIT - 1, "bpz.PH") for p in ph]
    v_ints = [parse_bounded_int(p, 0, LIMIT - 1, "bpz.PV") for p in pv]

    o_set = Set(o_list)
    b_list = sort(collect(setdiff(Set(i0_ints), o_set)))
    a_list = [p for p in x_ints if bit_test(v_ball, p)]
    d_list = [p for p in x_ints if bit_test(h_ball, p)]
    n_list = sort(collect(setdiff(Set(x_ints), union(Set(a_list), Set(d_list)))))

    factors = Dict{Char, Vector{Int}}(
        'B' => b_list, 'N' => n_list, 'A' => a_list, 'D' => d_list,
        'O' => o_list, 'H' => h_ints, 'V' => v_ints
    )
    sets = Dict{Char, BigInt}(k => check_independent_5d(f, "base." * string(k)) for (k, f) in factors)
    closed_map = Dict{Char, BigInt}(k => closed_bits(b) for (k, b) in sets)
    for (u, v) in BASE_EDGE_SET
        require((closed_map[u] & sets[v]) == 0, "base edge conflict")
    end

    even_bits = closed_map['N']
    odd_bits = closed_bits(sets['A'] | sets['D'])

    images = Dict{Char, Vector{Int}}(k => [transform_5d(p, 2) for p in f] for (k, f) in factors)
    fibers = Dict{Int, Set{Int}}()
    for pr in ("BB", "HD", "VA", "DV", "AH", "ON", "NO")
        ac, bc = pr[1], pr[2]
        for x in images[ac]
            s = get!(fibers, x) do
                Set{Int}()
            end
            for y in images[bc]
                push!(s, y)
            end
        end
    end
    require(exchanges isa Vector, "exchanges must be list")
    for (idx_e, item) in enumerate(exchanges)
        require((item isa Vector) && length(item) == 3, "exchange shape")
        sg = item[1]
        require(sg == "+" || sg == "-", "exchange sign")
        ex_x = parse_bounded_int(item[2], 0, LIMIT - 1, "exchange.x")
        ex_y = parse_bounded_int(item[3], 0, LIMIT - 1, "exchange.y")
        s = get!(fibers, ex_x) do
            Set{Int}()
        end
        if sg == "+"
            push!(s, ex_y)
        else
            require(ex_y in s, "exchange remove missing point")
            delete!(s, ex_y)
        end
    end

    fiber_sets = Dict{Int, BigInt}()
    support_bits = BigInt(0)
    for (x, fset) in fibers
        if !isempty(fset)
            fb = check_independent_5d(sort(collect(fset)), "fiber10")
            fiber_sets[x] = fb
            support_bits |= (BigInt(1) << x)
        end
    end

    j2 = 0
    q2 = 0
    for (x, fb) in fiber_sets
        neighbors = closed_bits(BigInt(1) << x) & support_bits & ((BigInt(1) << x) - BigInt(1))
        banned = closed_bits(fb)
        while neighbors != 0
            tz = trailing_zeros(neighbors)
            require((banned & fiber_sets[tz]) == 0, "10D fiber conflict")
            neighbors &= (neighbors - BigInt(1))
        end
        hits = (bit_test(even_bits, x) ? even_bits : BigInt(0)) |
               (bit_test(odd_bits, x) ? odd_bits : BigInt(0))
        j2 += count_ones(fb)
        q2 += count_ones(fb & xor(UNIVERSE, hits))
    end

    seed_sizes = Dict{Char, BigInt}(k => count_wt(count, length(v), 5) for (k, v) in factors)
    side_2 = (count_wt(count, j2 - q2, 10), count_wt(count, q2, 10))
    return factors, even_bits, odd_bits, seed_sizes, side_2, j2, q2
end

function verify_side_books(factors, even_bits::BigInt, odd_bits::BigInt, cert_factors, diff_factors, side_books, count::Counting)
    z_set = union(setdiff(Set(factors['N']), Set([4092, 15643])), Set([6494, 15685]))
    library = Vector{Vector{Int}}()
    for c in LABELS
        push!(library, factors[c])
    end
    push!(library, sort(collect(z_set)))

    require(cert_factors isa Vector, "cert_factors must be list")
    for f_pts in cert_factors
        require(f_pts isa Vector, "cert_factors item must be list")
        push!(library, [parse_bounded_int(p, 0, LIMIT - 1, "cert_factors") for p in f_pts])
    end

    require(diff_factors isa Vector, "diff_factors must be list")
    for entry in diff_factors
        require((entry isa Vector) && length(entry) >= 1, "diff_factors entry")
        parent = parse_bounded_int(entry[1], -1, length(library) - 1, "diff_factors.parent")
        start_s = parent == -1 ? Set{Int}() : Set(library[parent + 1])
        for k in 2:length(entry)
            t = parse_bounded_int(entry[k], 0, LIMIT - 1, "diff_factors.t")
            if t in start_s
                delete!(start_s, t)
            else
                push!(start_s, t)
            end
        end
        push!(library, sort(collect(start_s)))
    end

    n_lib = length(library)
    sets = [check_independent_5d(pts, "lib") for pts in library]
    balls = [closed_bits(b) for b in sets]
    table = Matrix{Bool}(undef, n_lib, n_lib)
    for i in 1:n_lib, j in 1:n_lib
        table[i, j] = (balls[i] & sets[j]) == 0
    end
    profiles = [parity_profile(pts, even_bits, odd_bits) for pts in library]
    wildcard = n_lib  # 0-based index in JSON; library factors are 0..(n_lib-1)

    sep_5d(x::Int, y::Int)::Bool = (x != wildcard && y != wildcard && table[x + 1, y + 1])

    require(side_books isa Dict, "side_books must be object")
    sides = Dict{Int, Tuple{BigInt, BigInt}}()
    book_counts = Dict{Int, Int}()
    for w in 3:9
        raw_rows = get_req(side_books, string(w), "side_books")
        require((raw_rows isa Vector) && !isempty(raw_rows), "side_books[w] nonempty")
        rows = Vector{Vector{Int}}(undef, length(raw_rows))
        for (ri, r) in enumerate(raw_rows)
            require((r isa Vector) && length(r) == w, "side_books row length")
            rows[ri] = [parse_bounded_int(a, 0, wildcard, "side_books.val") for a in r]
        end
        check_separated_rows(rows, sep_5d, "side_books[" * string(w) * "]")
        p_mass = BigInt(0)
        q_mass = BigInt(0)
        for row in rows
            tot = BigInt(1); non = BigInt(1); sing = BigInt(1); sgn = BigInt(1)
            wc = 0
            for a in row
                if a == wildcard
                    wc += 1
                else
                    p0, p1, p2, p3 = profiles[a + 1]
                    tot *= BigInt(p0)
                    non *= BigInt(p1)
                    sing *= BigInt(p2)
                    sgn *= BigInt(p3)
                end
            end
            q = tot - non + fld(sing - sgn, BigInt(2))
            fixed = 5 * (w - wc)
            p_mass += count_wt(count, tot - q, fixed, 5 * w - fixed)
            q_mass += count_wt(count, q, fixed, 5 * w - fixed)
        end
        sides[w] = (p_mass, q_mass)
        book_counts[w] = length(rows)
    end

    base_table = table[1:8, 1:8]
    base_profiles = profiles[1:8]
    return n_lib, sides, book_counts, (base_table, base_profiles)
end

function verify_batch_frames(base_data, count::Counting, needed_batches::Vector{Vector{Int}})
    table, profiles = base_data
    idx_map = Dict{Char, Vector{Int}}()
    for (k, a) in enumerate(FRAME_LETTERS[1:9])
        idx_map[a] = [FRAME_INDICES[k]]
    end
    idx_map['X'] = vcat(idx_map['W'], idx_map['D'])
    idx_map['Y'] = vcat(idx_map['Z'], idx_map['A'])
    for (a, seq) in idx_map
        check_separated_rows([[i] for i in seq], (i, j) -> table[i, j], "frame_idx")
    end
    for (a, b) in FRAME_EDGES
        for i in idx_map[a], j in idx_map[b]
            require(table[i, j], "frame base edge")
        end
        require((FRAME_FLIP[a], FRAME_FLIP[b]) in FRAME_EDGES, "frame flip edge")
    end

    function check_word_set(words_list::Vector{String}, n_len::Int, lbl::String)
        for w in words_list
            require(length(w) == n_len, lbl * " width")
        end
        check_separated_rows([collect(w) for w in words_list], (x, y) -> ((x, y) in FRAME_EDGES), lbl)
    end
    for (a, rw) in FRAME_RULE
        check_word_set(rw, 2, "frame_rule")
    end
    for (a, b) in FRAME_EDGES
        check_word_set(vcat(FRAME_RULE[a], FRAME_RULE[b]), 2, "frame_rule_edge")
    end
    for (n_len, wl) in FRAME_WORDS
        check_word_set(wl, n_len, "frame_words")
    end

    function frame_base(i::Int)::NTuple{3, BigInt}
        total, nonempty, singleton, signed = profiles[i]
        require(total == nonempty, "empty base parity mark")
        return (count_wt(count, total, 5), count_wt(count, singleton, 5), count_wt(count, signed, 5))
    end

    function join_frame(left::Tuple{Int, Dict{Char, NTuple{3, BigInt}}}, right::Tuple{Int, Dict{Char, NTuple{3, BigInt}}})
        k, l = left[1], right[1]
        left_d = copy(left[2])
        left_d['*'] = (free_wt(count, 5 * k), BigInt(0), BigInt(0))
        res = Dict{Char, NTuple{3, BigInt}}()
        for (a, rw) in FRAME_RULE
            t0 = BigInt(0); t1 = BigInt(0); t2 = BigInt(0)
            for pair in rw
                lx = left_d[pair[1]]
                ry = right[2][pair[2]]
                t0 += lx[1] * ry[1]
                t1 += lx[2] * ry[2]
                t2 += lx[3] * ry[3]
            end
            res[a] = (t0, t1, t2)
        end
        return (k + l, res)
    end

    base_f = Dict{Char, NTuple{3, BigInt}}()
    for (k, a) in enumerate(FRAME_LETTERS[1:9])
        base_f[a] = frame_base(FRAME_INDICES[k])
    end
    base_f['X'] = (base_f['W'][1] + base_f['D'][1], base_f['W'][2] + base_f['D'][2], base_f['W'][3] + base_f['D'][3])
    base_f['Y'] = (base_f['Z'][1] + base_f['A'][1], base_f['Z'][2] + base_f['A'][2], base_f['Z'][3] + base_f['A'][3])
    ta = (1, base_f)
    tb = (1, Dict{Char, NTuple{3, BigInt}}(a => base_f[FRAME_FLIP[a]] for a in FRAME_LETTERS))
    trees = Tuple{Int, Dict{Char, NTuple{3, BigInt}}}[ta]
    for _ in 2:7
        push!(trees, join_frame(trees[end], tb))
    end
    ba = join_frame(tb, ta)
    push!(trees, join_frame(trees[6], ba))
    push!(trees, join_frame(trees[6], join_frame(ba, ta)))
    frames = Dict{Int, Dict{Char, NTuple{3, BigInt}}}(t[1] => t[2] for t in trees)

    tables = Dict{Vector{Int}, Vector{BigInt}}()
    for batch in needed_batches
        m = length(batch)
        require(haskey(FRAME_WORDS, m), "invalid batch length")
        for k in batch
            require(haskey(frames, k), "invalid batch width")
        end
        bins = fill(BigInt(0), 1 << m)
        for word in FRAME_WORDS[m]
            terms = BigInt[BigInt(1)]
            for idx_w in 1:m
                k = batch[idx_w]
                c = word[idx_w]
                total, single, signed = frames[k][c]
                q = fld(single - signed, BigInt(2))
                p = total - q
                terms = vcat([x * p for x in terms], [x * q for x in terms])
            end
            for idx_b in 1:(1 << m)
                bins[idx_b] += terms[idx_b]
            end
        end
        tables[batch] = bins
    end
    return tables
end

# ---------------------------------------------------------------------------
# Marked 300-Coordinate Terminal Rectangles & Block Separations
# ---------------------------------------------------------------------------
struct NodeInfo
    width::Int
    weights::Dict{Char, BigInt}
    frame::Any          # nothing, ("f", sub), or (l_i, r_i) (0-based node indices)
    ordinary::Bool
    source::Any         # nothing, (src,), or (s_i, h_m, v_m)
end

# Unit in a piece factor list:
#   is_side == false: (i, a) where i is 0-based node index (or <0 for free slot), a::Char
#   is_side == true:  (l_i, kind::Char ('P'/'Q'), mode::Int (0=zero,1=flat,2=own))
struct FactorUnit
    is_side::Bool
    idx::Int
    ch::Char
    mode::Int
end

struct PieceSlot
    tok_i::Int
    tok_a::Char
    facs::Vector{FactorUnit}
    mark_level::Int
end

function Base.:(==)(a::PieceSlot, b::PieceSlot)
    return a.tok_i == b.tok_i && a.tok_a == b.tok_a && a.mark_level == b.mark_level && a.facs == b.facs
end
function Base.hash(a::PieceSlot, h::UInt)
    return hash(a.facs, hash(a.mark_level, hash(a.tok_a, hash(a.tok_i, h))))
end

const MODE_STR_TO_INT = Dict{String, Int}("zero" => 0, "flat" => 1, "own" => 2)

function side_weights_of_node(node::NodeInfo, mode::Int, sides::Dict{Int, Tuple{BigInt, BigInt}}, count::Counting)::Tuple{BigInt, BigInt}
    if mode == 0
        return (free_wt(count, node.width), BigInt(0))
    elseif mode == 2
        x = node.weights
        return (x['N'], x['A'] + x['D'])
    else
        require(mode == 1 && node.ordinary, "side code requires ordinary left")
        return sides[div(node.width, 5)]
    end
end

function assemble_nodes(instructions, seed_sizes::Dict{Char, BigInt}, sides::Dict{Int, Tuple{BigInt, BigInt}}, count::Counting)::Vector{NodeInfo}
    require((instructions isa Vector) && !isempty(instructions), "layout.nodes list")
    nodes = NodeInfo[]
    for ins in instructions
        require((ins isa Vector) && length(ins) >= 1, "node format")
        op = ins[1]
        if op == "b"
            require(length(ins) == 1, "node b arity")
            w = copy(seed_sizes)
            w['X'] = seed_sizes['N'] + seed_sizes['D']
            w['Y'] = seed_sizes['N'] + seed_sizes['A']
            push!(nodes, NodeInfo(5, w, nothing, true, nothing))
        elseif op == "f"
            require(length(ins) == 2, "node f arity")
            src = parse_bounded_int(ins[2], 0, length(nodes) - 1, "node.src")
            u = nodes[src + 1]
            w = Dict{Char, BigInt}(a => u.weights[FLIP_NODE[a]] for a in keys(FLIP_NODE))
            push!(nodes, NodeInfo(u.width, w, ("f", u.frame), u.ordinary, (src,)))
        elseif op == "p" || op == "h"
            if op == "p"
                require(length(ins) == 3, "node p arity")
                l_i = parse_bounded_int(ins[2], 0, length(nodes) - 1, "node.l")
                r_i = parse_bounded_int(ins[3], 0, length(nodes) - 1, "node.r")
                s_i = l_i; h_m = 2; v_m = 2
            else
                require(length(ins) == 6, "node h arity")
                l_i = parse_bounded_int(ins[2], 0, length(nodes) - 1, "node.l")
                r_i = parse_bounded_int(ins[3], 0, length(nodes) - 1, "node.r")
                s_i = parse_bounded_int(ins[4], 0, length(nodes) - 1, "node.s")
                hm_s = ins[5]; vm_s = ins[6]
                require((hm_s isa String) && haskey(MODE_STR_TO_INT, hm_s) &&
                        (vm_s isa String) && haskey(MODE_STR_TO_INT, vm_s), "node mode")
                h_m = MODE_STR_TO_INT[hm_s]
                v_m = MODE_STR_TO_INT[vm_s]
            end
            left_n = nodes[l_i + 1]; right_n = nodes[r_i + 1]; src_n = nodes[s_i + 1]
            require(src_n.frame == left_n.frame && src_n.width == left_n.width, "node source frame")
            x = left_n.weights; y = right_n.weights; z = src_n.weights
            ph, qh = side_weights_of_node(left_n, h_m, sides, count)
            pv, qv = side_weights_of_node(left_n, v_m, sides, count)
            w = Dict{Char, BigInt}()
            for (a, pairs) in FIXED_RULES
                s_val = BigInt(0)
                for (p0, p1) in pairs
                    s_val += x[p0] * y[p1]
                end
                w[a] = s_val
            end
            w['N'] = z['N'] * y['N'] + qh * y['D'] + qv * y['A']
            w['A'] = z['A'] * y['N'] + ph * y['D']
            w['D'] = z['D'] * y['N'] + pv * y['A']
            w['X'] = z['X'] * y['N'] + qh * y['D'] + free_wt(count, left_n.width) * y['A']
            w['Y'] = z['Y'] * y['N'] + free_wt(count, left_n.width) * y['D'] + qv * y['A']
            ordinary = (op == "p") && left_n.ordinary && right_n.ordinary
            push!(nodes, NodeInfo(left_n.width + right_n.width, w, (l_i, r_i), ordinary, (s_i, h_m, v_m)))
        else
            fail("node unknown instruction")
        end
    end
    return nodes
end

function verify_rectangles(seed_sizes, sides, layout, count::Counting, subcodes)
    nodes = assemble_nodes(get_req(layout, "nodes", "layout"), seed_sizes, sides, count)
    cmp_cache = Dict{Tuple{Int, Char, Int, Char}, Bool}()

    function compare_nodes(i::Int, a::Char, j::Int, b::Char)::Bool
        key = (i, a, j, b)
        if haskey(cmp_cache, key)
            return cmp_cache[key]
        end
        res = false
        if a == 'X'
            res = (b == 'A' || b == 'V') && compare_nodes(i, 'N', j, b)
        elseif a == 'Y'
            res = (b == 'D' || b == 'H') && compare_nodes(i, 'N', j, b)
        elseif b == 'X'
            res = (a == 'A' || a == 'V') && compare_nodes(i, a, j, 'N')
        elseif b == 'Y'
            res = (a == 'D' || a == 'H') && compare_nodes(i, a, j, 'N')
        else
            u = nodes[i + 1]; v = nodes[j + 1]
            if !((a, b) in BASE_EDGE_SET) || u.frame != v.frame
                res = false
            elseif i == j || haskey(FIXED_RULES, a) || haskey(FIXED_RULES, b)
                res = true
            elseif u.frame isa Tuple && u.frame[1] == "f"
                res = compare_nodes(u.source[1], FLIP_NODE[a], v.source[1], FLIP_NODE[b])
            elseif b == 'N'
                res = compare_nodes(j, b, i, a)
            else
                s_i, h_m, k_m = u.source
                t_i, g_m, m_m = v.source
                if a == 'N' && (b == 'A' ? (h_m > g_m) : (k_m > m_m))
                    res = false
                else
                    res = compare_nodes(s_i, a, t_i, b)
                end
            end
        end
        cmp_cache[key] = res
        return res
    end

    # layers(i, a) -> Vector of 3-tuples of Vector{Vector{FactorUnit}}
    layer_cache = Dict{Tuple{Int, Char}, Vector{NTuple{3, Vector{Vector{FactorUnit}}}}}()

    function get_layers(i::Int, a::Char)::Vector{NTuple{3, Vector{Vector{FactorUnit}}}}
        key = (i, a)
        if haskey(layer_cache, key)
            return layer_cache[key]
        end
        node = nodes[i + 1]
        res = Vector{NTuple{3, Vector{Vector{FactorUnit}}}}()
        if node.frame === nothing
            ev = [FactorUnit[FactorUnit(false, i, 'N', 0)]]
            od = [FactorUnit[FactorUnit(false, i, a, 0)]]
            push!(res, (ev, od, vcat(ev, od)))
        elseif node.frame isa Tuple && node.frame[1] == "f"
            res = get_layers(node.source[1], FLIP_NODE[a])
        else
            l_i, r_i = node.frame
            s_i, h_m, v_m = node.source
            first_m, second_m = (a == 'D') ? (h_m, v_m) : (v_m, h_m)
            function cut(kind::Char, mode::Int, letter::Char)::Vector{Vector{FactorUnit}}
                if kind == 'Q' && mode == 0
                    return Vector{FactorUnit}[]
                end
                return [FactorUnit[FactorUnit(true, l_i, kind, mode), FactorUnit(false, r_i, letter, 0)]]
            end
            src_layers = get_layers(s_i, a)
            rn = FactorUnit(false, r_i, 'N', 0)
            for lay in src_layers
                c1 = [vcat(p, [rn]) for p in lay[1]]
                c2 = [vcat(p, [rn]) for p in lay[2]]
                c3 = [vcat(p, [rn]) for p in lay[3]]
                push!(res, (c1, c2, c3))
            end
            x0, y0, z0 = res[1]
            extra = cut('Q', first_m, a)
            res[1] = (vcat(x0, extra), y0, vcat(z0, extra))
            push!(res, (cut('Q', second_m, FLIP_NODE[a]),
                        cut('P', second_m, FLIP_NODE[a]),
                        cut('P', 0, FLIP_NODE[a])))
        end
        layer_cache[key] = res
        return res
    end

    mass_cache = Dict{Tuple{Vector{FactorUnit}, Bool}, BigInt}()
    function piece_mass(facs::Vector{FactorUnit}, marked::Bool)::BigInt
        key = (facs, marked)
        if haskey(mass_cache, key)
            return mass_cache[key]
        end
        val = BigInt(1)
        for u in facs
            if !u.is_side
                if u.idx < 0
                    val *= free_wt(count, SLOT_WIDTHS[-u.idx])
                else
                    val *= nodes[u.idx + 1].weights[u.ch]
                end
            elseif !marked
                sw = side_weights_of_node(nodes[u.idx + 1], u.mode, sides, count)
                val *= (u.ch == 'Q' ? sw[2] : sw[1])
            end
        end
        mass_cache[key] = val
        return val
    end

    parts_cache = Dict{Tuple{Int, Int, Char}, Vector{PieceSlot}}()
    function get_parts(j::Int, ti::Int, ta::Char)::Vector{PieceSlot}
        key = (j, ti, ta)
        if haskey(parts_cache, key)
            return parts_cache[key]
        end
        res = PieceSlot[]
        if ti == -1
            require(ta == 'B', "invalid free slot")
            push!(res, PieceSlot(-1, 'B', [FactorUnit(false, -j, 'B', 0)], 0))
        else
            require(0 <= ti < length(nodes) && nodes[ti + 1].width == SLOT_WIDTHS[j] && haskey(FLIP_NODE, ta), "invalid token")
            if haskey(FIXED_RULES, ta)
                push!(res, PieceSlot(ti, ta, [FactorUnit(false, ti, ta, 0)], 0))
            else
                letter = (ta == 'A' || ta == 'Y') ? 'A' : 'D'
                col = (ta == 'N') ? 1 : ((ta == 'A' || ta == 'D') ? 2 : 3)
                tot_m = BigInt(0)
                for lay in get_layers(ti, letter)
                    for p in lay[col]
                        push!(res, PieceSlot(ti, ta, p, 0))
                        tot_m += piece_mass(p, false)
                    end
                end
                require(tot_m == nodes[ti + 1].weights[ta], "token mass mismatch")
            end
        end
        parts_cache[key] = res
        return res
    end

    function parse_single_char(s, ctx::String)::Char
        require((s isa String) && length(s) == 1, ctx * ": expected single char")
        return s[1]
    end

    function expand_cell(cell)::Vector{NTuple{3, PieceSlot}}
        require((cell isa Vector) && (length(cell) == 1 || length(cell) == 2), "cell length")
        parsed = Vector{NTuple{3, Tuple{Int, Char}}}()
        for triple in cell
            require((triple isa Vector) && length(triple) == 3, "triple length")
            t_arr = Tuple{Int, Char}[]
            for j in 1:3
                tok = triple[j]
                require((tok isa Vector) && length(tok) == 2, "token format")
                ti = parse_bounded_int(tok[1], -1, length(nodes) - 1, "token.idx")
                ta = parse_single_char(tok[2], "token.ch")
                get_parts(j, ti, ta)
                push!(t_arr, (ti, ta))
            end
            push!(parsed, (t_arr[1], t_arr[2], t_arr[3]))
        end
        out = NTuple{3, PieceSlot}[]
        if length(parsed) == 1
            t = parsed[1]
            for p1 in get_parts(1, t[1][1], t[1][2]),
                p2 in get_parts(2, t[2][1], t[2][2]),
                p3 in get_parts(3, t[3][1], t[3][2])
                push!(out, (p1, p2, p3))
            end
            return out
        end
        u = parsed[1]; v = parsed[2]
        j = (u[1][2] == 'X') ? 1 : 2
        other_j = 3 - j
        require(u[other_j] == v[other_j] && u[j][2] == 'X' && v[3][2] == 'X' &&
                u[3][2] == 'D' && v[j][2] == 'D' && u[j][1] == v[j][1] && u[3][1] == v[3][1],
                "invalid 2-triple cell shape")
        ndx = ('N', 'D', 'X')
        fixed_parts = get_parts(other_j, u[other_j][1], u[other_j][2])
        for a_lay in get_layers(u[j][1], 'D'), b_lay in get_layers(v[3][1], 'D')
            xm = sum((piece_mass(g, false) for g in a_lay[1]); init=BigInt(0))
            ym = sum((piece_mass(g, false) for g in a_lay[2]); init=BigInt(0))
            zm = sum((piece_mass(g, false) for g in a_lay[3]); init=BigInt(0))
            wm = sum((piece_mass(g, false) for g in b_lay[1]); init=BigInt(0))
            cm = sum((piece_mass(g, false) for g in b_lay[2]); init=BigInt(0))
            dm = sum((piece_mass(g, false) for g in b_lay[3]); init=BigInt(0))
            plan = (zm * cm + ym * wm >= xm * cm + ym * dm) ? ((3, 2), (2, 1)) : ((1, 2), (2, 3))
            for (li, ri) in plan
                for fp in fixed_parts, pf in a_lay[li], qf in b_lay[ri]
                    ps_j = PieceSlot(u[j][1], ndx[li], pf, 0)
                    ps_3 = PieceSlot(u[3][1], ndx[ri], qf, 0)
                    if j == 1
                        push!(out, (ps_j, fp, ps_3))
                    else
                        push!(out, (fp, ps_j, ps_3))
                    end
                end
            end
        end
        return out
    end

    function apply_marks(rows::Vector{NTuple{3, PieceSlot}}, runs)::Vector{NTuple{3, PieceSlot}}
        require(runs isa Vector, "marks runs list")
        expanded = Vector{Vector{Int}}()
        for run in runs
            require((run isa Vector) && length(run) >= 1, "marks run")
            cnt_r = parse_bounded_int(run[end], 0, 100000, "marks.count")
            ms = [parse_bounded_int(run[k], 1, 3, "marks.slot") for k in 1:(length(run) - 1)]
            for _ in 1:cnt_r
                push!(expanded, ms)
            end
        end
        require(length(expanded) == length(rows), "marks run length mismatch")
        out = Vector{NTuple{3, PieceSlot}}(undef, length(rows))
        for idx in 1:length(rows)
            row = rows[idx]
            ms = expanded[idx]
            require(length(Set(ms)) == length(ms) && length(ms) <= 2, "invalid mark slots")
            r1, r2, r3 = row[1], row[2], row[3]
            arr = PieceSlot[r1, r2, r3]
            for (lvl, a_slot) in enumerate(ms)
                ps = arr[a_slot]
                require(!isempty(ps.facs) && ps.facs[1].is_side, "marked unit must be side")
                u = ps.facs[1]
                require((u.mode == 1 || u.mode == 2) && 5 <= nodes[u.idx + 1].width <= 45 && nodes[u.idx + 1].ordinary, "invalid marked side")
                arr[a_slot] = PieceSlot(ps.tok_i, ps.tok_a, ps.facs, lvl)
            end
            out[idx] = (arr[1], arr[2], arr[3])
        end
        return out
    end

    # Tags: Vector{Tuple{Int, Int, Char}} -> (slot0, width//5, kind)
    function piece_tags(row::NTuple{3, PieceSlot})::Vector{Tuple{Int, Int, Char}}
        n_m = (row[1].mark_level > 0 ? 1 : 0) + (row[2].mark_level > 0 ? 1 : 0) + (row[3].mark_level > 0 ? 1 : 0)
        res = Vector{Tuple{Int, Int, Char}}(undef, n_m)
        for j in 1:3
            x = row[j]
            if x.mark_level > 0
                u = x.facs[1]
                res[x.mark_level] = (j - 1, div(nodes[u.idx + 1].width, 5), u.ch)
            end
        end
        return res
    end

    function conditional_sep(xt::Vector{Tuple{Int, Int, Char}}, yt::Vector{Tuple{Int, Int, Char}})::Bool
        n = min(length(xt), length(yt))
        for k in 1:n
            if xt[k] == yt[k]
                continue
            end
            return xt[k][1] == yt[k][1] && xt[k][2] == yt[k][2]
        end
        return false
    end

    sep_piece_cache = Dict{Tuple{PieceSlot, PieceSlot}, Bool}()
    function sep_piece(x::PieceSlot, y::PieceSlot)::Bool
        key = (x, y)
        if haskey(sep_piece_cache, key)
            return sep_piece_cache[key]
        end
        res = false
        if min(x.tok_i, y.tok_i) >= 0
            if ((x.mark_level == 0 && y.mark_level == 0) || haskey(FIXED_RULES, x.tok_a) || haskey(FIXED_RULES, y.tok_a)) &&
               compare_nodes(x.tok_i, x.tok_a, y.tok_i, y.tok_a)
                res = true
            else
                lx = length(x.facs); ly = length(y.facs)
                kmax = min(lx, ly)
                for k in 0:(kmax - 1)
                    p = x.facs[lx - k]
                    q = y.facs[ly - k]
                    if nodes[p.idx + 1].width != nodes[q.idx + 1].width
                        break
                    end
                    if !p.is_side && !q.is_side && compare_nodes(p.idx, p.ch, q.idx, q.ch)
                        res = true
                        break
                    end
                    if p.is_side && q.is_side && p.idx == q.idx && p.ch != q.ch
                        em = (x.mark_level > 0) ? 3 : p.mode
                        fm = (y.mark_level > 0) ? 3 : q.mode
                        if p.ch == 'P'
                            em, fm = fm, em
                        end
                        if (em == fm && fm != 3) || fm == 2
                            res = true
                            break
                        end
                    end
                end
            end
        end
        sep_piece_cache[key] = res
        return res
    end

    raw_cells = get_req(layout, "cells", "layout")
    raw_marks = get_req(layout, "marks", "layout")
    raw_blocks = get_req(layout, "blocks", "layout")
    raw_rows = get_req(layout, "rows", "layout")
    require((raw_cells isa Vector) && (raw_marks isa Vector) && length(raw_cells) == length(raw_marks), "cells/marks length")
    require((raw_blocks isa Vector) && !isempty(raw_blocks), "layout.blocks nonempty")

    original = [expand_cell(c) for c in raw_cells]
    marked = [apply_marks(original[k], raw_marks[k]) for k in 1:length(original)]
    blocks = Vector{Vector{Int}}(undef, length(raw_blocks))
    for (bi, blk) in enumerate(raw_blocks)
        require((blk isa Vector) && !isempty(blk), "blocks item")
        blocks[bi] = [parse_bounded_int(ci, 0, length(original) - 1, "blocks.ci") + 1 for ci in blk]
    end

    # Key type for block masses: Vector{Tuple{Int, Char}} (0, 1, or 2 elements)
    function check_blocks(cell_rows::Vector{Vector{NTuple{3, PieceSlot}}}, lbl::String)
        words = NTuple{3, PieceSlot}[]
        ids = Int[]
        n_blk = length(blocks)
        sizes = [Dict{Vector{Tuple{Int, Char}}, BigInt}() for _ in 1:n_blk]
        for (bi, blk) in enumerate(blocks)
            for ci in blk
                for row in cell_rows[ci]
                    push!(ids, bi)
                    push!(words, row)
                    tgs = piece_tags(row)
                    key = Tuple{Int, Char}[(t[2], t[3]) for t in tgs]
                    mval = piece_mass(row[1].facs, row[1].mark_level > 0) *
                           piece_mass(row[2].facs, row[2].mark_level > 0) *
                           piece_mass(row[3].facs, row[3].mark_level > 0)
                    sizes[bi][key] = get(sizes[bi], key, BigInt(0)) + mval
                end
            end
        end

        nw_rows = length(words)
        nw = cld(nw_rows, 64)
        cols = [Dict{PieceSlot, Vector{UInt64}}() for _ in 1:3]
        for (i, row) in enumerate(words)
            idx0 = i - 1
            for j in 1:3
                m = get!(cols[j], row[j]) do
                    zeros(UInt64, nw)
                end
                set_bit!(m, idx0)
            end
        end
        at_cache = [Dict{PieceSlot, Vector{UInt64}}() for _ in 1:3]
        function get_at(j::Int, x::PieceSlot)
            d = at_cache[j]
            if haskey(d, x)
                return d[x]
            end
            m = zeros(UInt64, nw)
            for (y, ym) in cols[j]
                if !sep_piece(x, y)
                    or_words!(m, ym)
                end
            end
            d[x] = m
            return m
        end

        masks = [zeros(UInt64, nw) for _ in 1:n_blk]
        for (i, bi) in enumerate(ids)
            set_bit!(masks[bi], i - 1)
        end
        labels_list = [piece_tags(w) for w in words]
        edges = Matrix{Bool}(undef, n_blk, n_blk)
        for a in 1:n_blk, b in 1:n_blk
            edges[a, b] = (a != b)
        end
        full_m = full_word_mask(nw_rows)
        buf = Vector{UInt64}(undef, nw)
        for i in 1:nw_rows
            row = words[i]
            idx0 = i - 1
            copyto!(buf, full_m)
            # Zero out all bits >= idx0
            hi_w = (idx0 >>> 6) + 1
            hi_b = idx0 & 63
            buf[hi_w] &= (UInt64(1) << hi_b) - UInt64(1)
            @inbounds for k in (hi_w + 1):nw
                buf[k] = UInt64(0)
            end
            for j in 1:3
                if !and_words!(buf, get_at(j, row[j]))
                    break
                end
            end
            ab = ids[i]
            for bb in 1:n_blk
                if ab != bb && !edges[ab, bb]
                    continue
                end
                bmask = masks[bb]
                conflict_found = false
                @inbounds for kw in 1:hi_w
                    cw = buf[kw] & bmask[kw]
                    while cw != UInt64(0)
                        tz = trailing_zeros(cw)
                        j_idx = ((kw - 1) << 6) + tz + 1
                        if !conditional_sep(labels_list[i], labels_list[j_idx])
                            require(ab != bb, lbl * ": conflict within block")
                            edges[ab, bb] = false
                            edges[bb, ab] = false
                            conflict_found = true
                            break
                        end
                        cw &= (cw - UInt64(1))
                    end
                    if conflict_found
                        break
                    end
                end
            end
        end
        return sizes, edges
    end

    left_blk, left_edges = check_blocks(marked, "left_blocks")
    right_blk, right_edges = check_blocks(original, "right_blocks")

    require((raw_rows isa Vector) && !isempty(raw_rows), "layout.rows nonempty")
    pairs = Tuple{Int, Int}[]
    for pr in raw_rows
        require((pr isa Vector) && length(pr) == 2, "rows pair shape")
        p0 = parse_bounded_int(pr[1], 0, length(blocks) - 1, "rows.0") + 1
        p1 = parse_bounded_int(pr[2], 0, length(blocks) - 1, "rows.1") + 1
        push!(pairs, (p0, p1))
    end
    tagged = [[(1, p[1]), (2, p[2])] for p in pairs]
    check_separated_rows(tagged, (x, y) -> (x[1] == 1 ? left_edges[x[2], y[2]] : right_edges[x[2], y[2]]), "terminal_rows_lr")
    check_separated_rows(tagged, (x, y) -> left_edges[x[2], y[2]], "terminal_rows_ll")

    empty_key = Tuple{Int, Char}[]
    grouped = Dict{Vector{Tuple{Int, Char}}, BigInt}()
    for (i, j) in pairs
        rj0 = get(right_blk[j], empty_key, BigInt(0))
        for (tag, val) in left_blk[i]
            grouped[tag] = get(grouped, tag, BigInt(0)) + val * rj0
        end
    end

    # result maps Tuple{Int, Char} (or (0, ' ') for None) -> BigInt
    NONE_TAG = (0, ' ')
    result = Dict{Tuple{Int, Char}, BigInt}()
    for (k, val) in grouped
        if length(k) < 2
            tk = isempty(k) ? NONE_TAG : k[1]
            result[tk] = get(result, tk, BigInt(0)) + val
        end
    end
    sec_set = Set{Tuple{Tuple{Int, Char}, Int}}()
    for k in keys(grouped)
        if length(k) == 2
            push!(sec_set, (k[1], k[2][1]))
        end
    end
    for (s_tag, kw) in sort(collect(sec_set))
        pv = get(grouped, Tuple{Int, Char}[s_tag, (kw, 'P')], BigInt(0))
        qv = get(grouped, Tuple{Int, Char}[s_tag, (kw, 'Q')], BigInt(0))
        val = BigInt(0)
        sc = subcodes[kw]
        for idx0 in 0:(length(sc) - 1)
            bc = count_ones(idx0)
            val += sc[idx0 + 1] * (pv^(4 - bc)) * (qv^bc)
        end
        require(val > 0, "empty secondary family")
        result[s_tag] = get(result, s_tag, BigInt(0)) + isqrt(isqrt(val))
    end

    require(get(result, NONE_TAG, BigInt(0)) > 0, "missing unmarked anchor coefficient")
    for k in 1:9, role in ('P', 'Q')
        require(get(result, (k, role), BigInt(0)) > 0, "missing anchor coefficient")
    end
    return result, left_blk, pairs
end

# ---------------------------------------------------------------------------
# Exact 10^45-Floored Rational Filling Lemma Verification
# ---------------------------------------------------------------------------
lower_grid(x::Rational{BigInt})::Rational{BigInt} = fld(numerator(x) * GRID, denominator(x)) // GRID

struct Mass
    value::Rational{BigInt}
    counts::NTuple{9, Rational{BigInt}}
end

const ZERO_R = BigInt(0) // BigInt(1)
const ONE_R = BigInt(1) // BigInt(1)
const ZERO_COUNTS = (ZERO_R, ZERO_R, ZERO_R, ZERO_R, ZERO_R, ZERO_R, ZERO_R, ZERO_R, ZERO_R)
Mass() = Mass(ZERO_R, ZERO_COUNTS)
Mass(v::Rational{BigInt}) = Mass(v, ZERO_COUNTS)

mass_add(a::Mass, b::Mass)::Mass = Mass(a.value + b.value, ntuple(k -> a.counts[k] + b.counts[k], 9))
mass_mul(a::Mass, b::Mass)::Mass = Mass(a.value * b.value, ntuple(k -> a.counts[k] * b.value + b.counts[k] * a.value, 9))

function mass_quarter(m::Mass)::Mass
    require(m.value > 0, "empty group of four")
    num_q = (GRID^4) * (denominator(m.value)^3)
    den_q = numerator(m.value)^3
    factor = isqrt(isqrt(fld(num_q, den_q))) // GRID
    require(factor > 0, "empty fourth-root bound")
    return Mass(factor * m.value, ntuple(k -> (factor * m.counts[k]) // BigInt(4), 9))
end

function verify_anchors_exact(layout, tables, anchors, blocks, row_pairs, count::Counting)::BigInt
    denom = parse_strict_uint_str(get_req(layout, "denominator", "layout"), "layout.denominator", false)
    raw_prices = get_req(layout, "prices", "layout")
    require((raw_prices isa Vector) && length(raw_prices) == 9, "layout.prices length 9")
    gamma = [parse_strict_uint_str(raw_prices[k], "layout.prices", false) // denom for k in 1:9]

    weight(n::BigInt, len::Int)::Rational{BigInt} = lower_grid(n // free_wt(count, len))

    NONE_TAG = (0, ' ')
    c_map = Dict{Tuple{Int, Char}, Rational{BigInt}}()
    for (s, v) in anchors
        c_map[s] = weight(v, 300 - (s == NONE_TAG ? 0 : 5 * s[1]))
    end
    require(ZERO_R < c_map[NONE_TAG] < ONE_R, "unmarked anchor coefficient out of (0,1)")

    rows_w = Dict{Vector{Int}, Vector{Tuple{Vector{Tuple{Int, Char}}, Rational{BigInt}}}}()
    for (batch, bins) in tables
        lst = Tuple{Vector{Tuple{Int, Char}}, Rational{BigInt}}[]
        tot_len = 5 * sum(batch)
        for mask in 0:(length(bins) - 1)
            types = Tuple{Int, Char}[(batch[i], ((mask >>> (i - 1)) & 1) == 0 ? 'P' : 'Q') for i in 1:length(batch)]
            push!(lst, (types, weight(bins[mask + 1], tot_len)))
        end
        rows_w[batch] = lst
    end

    right_mass = Dict{Tuple{Int, Char}, Mass}((k, r) => Mass() for k in 1:9 for r in ('P', 'Q'))
    probs = fill(ZERO_R, 9)
    raw_right = get_req(layout, "right", "layout")
    require((raw_right isa Vector) && !isempty(raw_right), "layout.right nonempty")
    for item in raw_right
        require((item isa Vector) && length(item) >= 3, "layout.right item shape")
        num_r = parse_strict_uint_str(item[1], "layout.right.num", false)
        batch = [parse_bounded_int(item[k], 1, 9, "layout.right.b") for k in 3:length(item)]
        j_pos = parse_bounded_int(item[2], 0, length(batch) - 1, "layout.right.j") + 1
        chance = num_r // denom
        probs[batch[j_pos]] += chance
        other_cnts = ntuple(k -> begin
            cnt = 0
            for idx in 1:length(batch)
                if idx != j_pos && batch[idx] == k
                    cnt += 1
                end
            end
            cnt
        end, 9)
        for (types, w) in rows_w[batch]
            val = chance * w
            for i in 1:length(types)
                if i != j_pos
                    t = types[i]
                    val *= c_map[t] / gamma[t[1]]
                end
            end
            val = lower_grid(val)
            add_m = Mass(val, ntuple(k -> val * BigInt(other_cnts[k]), 9))
            tj = types[j_pos]
            right_mass[tj] = mass_add(right_mass[tj], add_m)
        end
    end
    for k in 1:9
        require(probs[k] == ONE_R, "right probability sum != 1")
    end

    local_blk = Vector{Dict{Vector{Tuple{Int, Char}}, Rational{BigInt}}}(undef, length(blocks))
    for (bi, row) in enumerate(blocks)
        d = Dict{Vector{Tuple{Int, Char}}, Rational{BigInt}}()
        for (seq, v) in row
            s_w = sum((t[1] for t in seq); init=0)
            d[seq] = weight(v, 150 - 5 * s_w)
        end
        local_blk[bi] = d
    end
    totals = Vector{Mass}(undef, length(local_blk))
    for (bi, row) in enumerate(local_blk)
        acc = Mass()
        for (seq, w) in row
            cur = Mass(w)
            for t in seq
                cur = mass_mul(cur, right_mass[t])
            end
            acc = mass_add(acc, cur)
        end
        totals[bi] = acc
    end

    grouped = Dict{Vector{Tuple{Int, Char}}, Mass}()
    for (i, j) in row_pairs
        tj = totals[j]
        for (seq, w) in local_blk[i]
            prev = get(grouped, seq, Mass())
            grouped[seq] = mass_add(prev, mass_mul(Mass(w), tj))
        end
    end

    function fill_batch(batch::Vector{Int}, lookup::Function)::Mass
        acc = Mass()
        for (types, w) in rows_w[batch]
            cur = Mass(w)
            for t in types
                cur = mass_mul(cur, lookup(t))
            end
            acc = mass_add(acc, cur)
        end
        return acc
    end

    sec_set = Set{Tuple{Tuple{Int, Char}, Int}}()
    for seq in keys(grouped)
        if length(seq) == 2
            push!(sec_set, (seq[1], seq[2][1]))
        end
    end
    for (s_tag, kw) in sort(collect(sec_set))
        grp = fill_batch([kw, kw, kw, kw], t -> get(grouped, Tuple{Int, Char}[s_tag, t], Mass()))
        sk = Tuple{Int, Char}[s_tag]
        grouped[sk] = mass_add(get(grouped, sk, Mass()), mass_quarter(grp))
    end

    support = fill(ZERO_R, 9)
    contributions = Tuple{Rational{BigInt}, Mass, Vector{Int}}[]
    raw_left = get_req(layout, "left", "layout")
    require((raw_left isa Vector) && !isempty(raw_left), "layout.left nonempty")
    for item in raw_left
        require((item isa Vector) && length(item) >= 2, "layout.left item shape")
        num_l = parse_strict_uint_str(item[1], "layout.left.num", false)
        batch = [parse_bounded_int(item[k], 1, 9, "layout.left.b") for k in 2:length(item)]
        beta = num_l // denom
        for k in batch
            support[k] += beta
        end
        grp = fill_batch(batch, t -> get(grouped, Tuple{Int, Char}[t], Mass()))
        push!(contributions, (beta, grp, batch))
    end

    empty_seq = Tuple{Int, Char}[]
    z = ONE_R - sum(support)
    g0 = get(grouped, empty_seq, Mass())
    require(ZERO_R < z < g0.value, "unmarked target surplus <= 0 or z <= 0")
    for k in 1:9
        require(support[k] > ZERO_R, "unused first width")
    end
    for (_, grp, batch) in contributions
        rhs = ONE_R
        for k in batch
            rhs *= support[k]
        end
        require(grp.value >= rhs, "target batch inequality failed")
    end

    push!(contributions, (z, g0, Int[]))
    demand = Vector{Rational{BigInt}}(undef, 9)
    for k in 1:9
        dk = ZERO_R
        for (pb, mb, _) in contributions
            dk += pb * mb.counts[k] / mb.value
        end
        demand[k] = dk
    end
    scale = sum(demand) / (ONE_R - c_map[NONE_TAG])
    for k in 1:9
        require(ZERO_R < demand[k] <= scale * gamma[k], "anchor supply inequality failed")
    end

    diff_surp = g0.value - z
    return fld(numerator(diff_surp) * GRID, denominator(diff_surp))
end

# ---------------------------------------------------------------------------
# Top-Level Verification & Built-in Negative Controls (20/20)
# ---------------------------------------------------------------------------
function verify_cert_obj(cert)
    require(cert isa Dict, "root must be JSON object")
    require(get_req(cert, "schema_version", "root") == "c9a_lb_cert_v1", "invalid schema_version")
    require(get_req(cert, "world_record_id", "root") == "WR_83", "invalid world_record_id")
    require(get_req(cert, "constant", "root") == "C_9a", "invalid constant")
    require(get_req(cert, "direction", "root") == "LB", "invalid direction")
    uncond = get_req(cert, "unconditional", "root")
    require(uncond === true, "WR #83 C_9a LB must have unconditional == true")

    sota = get_req(cert, "sota_reference", "root")
    sota_sha = sha256_str(canonical_json_str(sota))
    require(sota_sha == PINNED_SOTA_SHA256, "sota_reference SHA-256 mismatch")

    sota_main = parse_rat(get_req(sota, "live_main_sota_lb", "sota"), "sota.main")
    sota_pr1088 = parse_rat(get_req(sota, "live_pr1088_sota_lb", "sota"), "sota.pr1088")
    sota_pr1101 = parse_rat(get_req(sota, "live_pr1101_sota_lb", "sota"), "sota.pr1101")

    params = get_req(cert, "parameters", "root")
    base_len = parse_bounded_int(get_req(params, "base_length", "parameters"), 300, 300, "parameters.base_length")
    require(2 * sum(SLOT_WIDTHS) == base_len && base_len == 300, "base length must equal 300")
    grid_scale = parse_strict_uint_str(get_req(params, "grid_scale", "parameters"), "parameters.grid_scale", false)
    require(grid_scale == GRID, "grid_scale must equal 10^45")

    claimed_lb = parse_rat(get_req(params, "claimed_lb", "parameters"), "parameters.claimed_lb")
    require(claimed_lb > sota_pr1101 && sota_pr1101 > sota_pr1088 && sota_pr1088 > sota_main,
            "claimed_lb does not strictly beat live main and open PRs")

    dw = get_req(cert, "derived_witness", "root")
    dw_n5d = parse_bounded_int(get_req(dw, "n_5d_factors", "derived_witness"), 1, 10000, "derived_witness.n_5d_factors")
    dw_nex = parse_bounded_int(get_req(dw, "n_exchanges", "derived_witness"), 0, 1000000, "derived_witness.n_exchanges")
    exp_surp = parse_strict_uint_str(get_req(dw, "expected_surplus_1e45", "derived_witness"), "derived_witness.expected_surplus_1e45", false)

    count = Counting(numerator(claimed_lb), denominator(claimed_lb))
    seed = get_req(cert, "bpz_seed", "root")
    exchanges = get_req(cert, "exchanges", "root")
    require((exchanges isa Vector) && length(exchanges) == dw_nex, "n_exchanges witness mismatch")

    factors, even_bits, odd_bits, seed_sizes, side_2, j2, q2 = verify_base_and_10d(seed, exchanges, count)

    n_lib, sides, book_counts, base_data = verify_side_books(
        factors, even_bits, odd_bits,
        get_req(cert, "cert_factors", "root"),
        get_req(cert, "diff_factors", "root"),
        get_req(cert, "side_books", "root"),
        count
    )
    require(n_lib == dw_n5d, "n_5d_factors witness mismatch")
    sides[2] = side_2

    dw_bs = get_req(dw, "side_book_sizes", "derived_witness")
    require(dw_bs isa Dict, "derived_witness.side_book_sizes")
    for w in 3:9
        exp_sz = parse_bounded_int(get_req(dw_bs, string(w), "derived_witness.side_book_sizes"), 1, 100000, "side_book_sizes")
        require(book_counts[w] == exp_sz, "side_book_sizes mismatch")
    end

    layout = get_req(cert, "layout", "root")
    needed_set = Set{Vector{Int}}()
    raw_left = get_req(layout, "left", "layout")
    require(raw_left isa Vector, "layout.left list")
    for item in raw_left
        require((item isa Vector) && length(item) >= 2, "layout.left item")
        push!(needed_set, [parse_bounded_int(item[k], 1, 9, "layout.left.b") for k in 2:length(item)])
    end
    raw_right = get_req(layout, "right", "layout")
    require(raw_right isa Vector, "layout.right list")
    for item in raw_right
        require((item isa Vector) && length(item) >= 3, "layout.right item")
        push!(needed_set, [parse_bounded_int(item[k], 1, 9, "layout.right.b") for k in 3:length(item)])
    end
    for k in 1:9
        push!(needed_set, [k, k, k, k])
    end

    tables = verify_batch_frames(base_data, count, sort(collect(needed_set)))
    subcodes = Dict{Int, Vector{BigInt}}(k => tables[[k, k, k, k]] for k in 1:9)
    anchors, blocks, row_pairs = verify_rectangles(seed_sizes, sides, layout, count, subcodes)
    surplus = verify_anchors_exact(layout, tables, anchors, blocks, row_pairs, count)
    require(surplus > 0, "surplus must be strictly positive")
    require(surplus == exp_surp, "surplus_1e45 witness mismatch")

    return (
        sota_sha = sota_sha,
        n_lib = n_lib,
        j2 = j2,
        q2 = q2,
        total_side_rows = sum(values(book_counts)),
        surplus = surplus,
        claimed_lb = claimed_lb,
        sota_main = sota_main,
        sota_pr1101 = sota_pr1101,
        gain_main = claimed_lb - sota_main,
        gain_pr1101 = claimed_lb - sota_pr1101
    )
end

function expect_reject(name::String, fn::Function)
    rejected = false
    try
        fn()
    catch e
        if e isa VerificationError
            rejected = true
        else
            rethrow(e)
        end
    end
    if !rejected
        fail("Negative control " * name * " FAILED TO REJECT")
    end
end

function run_negative_controls(base_cert)::Int
    expect_reject("NC-01_float_literal", () -> strict_json_loads_str("{\"x\": 3.258849}"))
    expect_reject("NC-02_sci_notation", () -> strict_json_loads_str("{\"x\": 1e-9}"))
    expect_reject("NC-03_nan_token", () -> strict_json_loads_str("{\"x\": NaN}"))
    expect_reject("NC-04_nested_dup_key", () -> strict_json_loads_str("{\"a\": {\"k\": 1, \"k\": 2}}"))
    expect_reject("NC-05_invalid_unicode", () -> strict_json_loads_str("{\"s\": \"\\uZZZZ\"}"))
    expect_reject("NC-06_lone_surrogate", () -> strict_json_loads_str("{\"s\": \"\\uD800\"}"))
    expect_reject("NC-07_non_ascii_digit", () -> parse_rat("\u0661/2", "nc07"))
    expect_reject("NC-08_superscript_digit", () -> parse_rat("\u00b2/3", "nc08"))

    c = deepcopy(base_cert); c["unconditional"] = false
    expect_reject("NC-09_forged_unconditional_false", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["sota_reference"]["live_pr1101_sota_lb"] = "3/1"
    expect_reject("NC-10_forged_sota_pin", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); push!(c["cert_factors"][1], mod(c["cert_factors"][1][1] + BigInt(1), BigInt(LIMIT)))
    expect_reject("NC-11_non_independent_5d_factor", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); push!(c["exchanges"], Any["+", BigInt(0), BigInt(0)]); c["derived_witness"]["n_exchanges"] += BigInt(1)
    expect_reject("NC-12_10d_fiber_conflict", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); push!(c["side_books"]["3"], copy(c["side_books"]["3"][1])); c["derived_witness"]["side_book_sizes"]["3"] += BigInt(1)
    expect_reject("NC-13_side_book_conflict", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["side_books"]["3"][1] = Any[BigInt(218), BigInt(218), BigInt(218)]
    expect_reject("NC-14_all_wildcard_row_conflict", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["layout"]["right"][1][1] = string(parse(BigInt, c["layout"]["right"][1][1]) + BigInt(1))
    expect_reject("NC-15_right_prob_sum_mismatch", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["parameters"]["claimed_lb"] = "3258849410000000/1000000000000000"
    expect_reject("NC-16_inflated_claimed_lb", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["layout"]["left"][1][1] = string(parse(BigInt, c["layout"]["left"][1][1]) + BigInt(10)^40)
    expect_reject("NC-17_target_batch_violation", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["layout"]["prices"][1] = string(fld(parse(BigInt, c["layout"]["prices"][1]), BigInt(2)))
    expect_reject("NC-18_anchor_supply_violation", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["derived_witness"]["expected_surplus_1e45"] = "1"
    expect_reject("NC-19_surplus_witness_mismatch", () -> verify_cert_obj(c))

    c = deepcopy(base_cert); c["derived_witness"]["n_5d_factors"] = BigInt(10)^40
    expect_reject("NC-20_huge_int_bounds", () -> verify_cert_obj(c))

    return 20
end

function main()::Int
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "c9a_lb_cert.json")
    try
        sha256_self_test()
        raw_bytes = read(cert_path)
        cert_sha = sha256_hex(raw_bytes)
        cert = strict_json_loads(raw_bytes)
        res = verify_cert_obj(cert)
        nc_passed = run_negative_controls(cert)

        println("C_9a LB INDEPENDENT VERIFICATION")
        println("CERT_SHA256: ", cert_sha)
        println("SOTA_PIN_SHA256: ", res.sota_sha)
        println("UNCONDITIONAL: true")
        println("CONSTRUCTION: base_len=300 factors_5d=", res.n_lib, " fiber10_j=", res.j2, " fiber10_q=", res.q2, " side_rows=", res.total_side_rows)
        println("SURPLUS_1E45: ", res.surplus)
        println("CLAIMED_LB: ", numerator(res.claimed_lb), "/", denominator(res.claimed_lb))
        println("CLAIMED_LB_DEC15: ", format_decimal_trunc(res.claimed_lb, 15))
        println("SOTA_MAIN_LB: ", numerator(res.sota_main), "/", denominator(res.sota_main))
        println("SOTA_PR1101_LB: ", numerator(res.sota_pr1101), "/", denominator(res.sota_pr1101))
        println("GAIN_VS_MAIN: ", numerator(res.gain_main), "/", denominator(res.gain_main))
        println("GAIN_VS_PR1101: ", numerator(res.gain_pr1101), "/", denominator(res.gain_pr1101))
        println("NEGATIVE_CONTROLS: ", nc_passed, "/", nc_passed, " REJECTED")
        println("VERDICT: PASS")
        return 0
    catch e
        if e isa VerificationError
            println("REJECTED: ", e.msg)
            return 1
        elseif e isa SystemError
            println("REJECTED: file read error")
            return 1
        else
            println("REJECTED: unexpected error: ", typeof(e))
            return 1
        end
    end
end

exit(main())
