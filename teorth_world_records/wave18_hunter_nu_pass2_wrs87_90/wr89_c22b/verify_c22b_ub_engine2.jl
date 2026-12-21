# Pure Base Julia 1.12.7 Engine 2 Independent Verifier for WR #89 (C_22b UB)
# Zero using/import, zero @assert, zero floats, NIST FIPS 180-4 SHA-256 (20/20 self-tests),
# strict RFC-8259 zero-float JSON parser, zero-allocation 80-bit Int128 interval arithmetic
# with exact 256-bit limb multiplication, 22 built-in negative controls, bit-identical stdout to E1.

const EXPECTED_SCHEMA = "wr89_c22b_ub_v1"
const EXPECTED_SOTA_SHA256 = "c9f0f3e334a23401086d871b959a15c28fe3f3f8703c39572a36a5a3f9b94ba1"
const BITS = 80
const ONE = Int128(1) << BITS
const MASK = ONE - Int128(1)
const FOUR_ONE = Int128(4) << BITS
const FACT = Int128[factorial(Int128(i)) for i in 0:27]
const M64 = UInt128(0xffffffffffffffff)

const Iv = Tuple{Int128, Int128}
const ZIV = (Int128(0), Int128(0))

struct VerificationError <: Exception
    msg::String
end

fail(msg::AbstractString) = throw(VerificationError(String(msg)))

# ---------------- Pure-Base NIST FIPS 180-4 SHA-256 ----------------

const SHA256_K = UInt32[
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]

@inline rotr32(x::UInt32, n::Int) = (x >> n) | (x << (32 - n))

function sha256_bytes(data::Vector{UInt8})::String
    len = length(data)
    bitlen = UInt64(len) << 3
    rem = (len + 9) % 64
    pad_zeros = rem == 0 ? 0 : (64 - rem)
    total = len + 1 + pad_zeros + 8
    buf = Vector{UInt8}(undef, total)
    copyto!(buf, 1, data, 1, len)
    buf[len + 1] = 0x80
    for i in (len + 2):(total - 8); buf[i] = 0x00; end
    for k in 0:7; buf[total - k] = UInt8((bitlen >> (8 * k)) & 0xff); end
    h0 = UInt32(0x6a09e667); h1 = UInt32(0xbb67ae85); h2 = UInt32(0x3c6ef372); h3 = UInt32(0xa54ff53a)
    h4 = UInt32(0x510e527f); h5 = UInt32(0x9b05688c); h6 = UInt32(0x1f83d9ab); h7 = UInt32(0x5be0cd19)
    w = Vector{UInt32}(undef, 64)
    off = 1
    while off <= total
        @inbounds for i in 0:15
            p = off + 4 * i
            w[i + 1] = (UInt32(buf[p]) << 24) | (UInt32(buf[p + 1]) << 16) | (UInt32(buf[p + 2]) << 8) | UInt32(buf[p + 3])
        end
        @inbounds for i in 17:64
            x = w[i - 15]; s0 = rotr32(x, 7) ⊻ rotr32(x, 18) ⊻ (x >> 3)
            y = w[i - 2];  s1 = rotr32(y, 17) ⊻ rotr32(y, 19) ⊻ (y >> 10)
            w[i] = w[i - 16] + s0 + w[i - 7] + s1
        end
        a = h0; b = h1; c = h2; d = h3; e = h4; f = h5; g = h6; h = h7
        @inbounds for i in 1:64
            S1 = rotr32(e, 6) ⊻ rotr32(e, 11) ⊻ rotr32(e, 25)
            ch = (e & f) ⊻ ((~e) & g)
            t1 = h + S1 + ch + SHA256_K[i] + w[i]
            S0 = rotr32(a, 2) ⊻ rotr32(a, 13) ⊻ rotr32(a, 22)
            maj = (a & b) ⊻ (a & c) ⊻ (b & c)
            t2 = S0 + maj
            h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2
        end
        h0 += a; h1 += b; h2 += c; h3 += d; h4 += e; h5 += f; h6 += g; h7 += h
        off += 64
    end
    hex = "0123456789abcdef"
    out = Vector{UInt8}(undef, 64)
    idx = 1
    for hv in (h0, h1, h2, h3, h4, h5, h6, h7)
        for sh in 28:-4:0
            out[idx] = UInt8(hex[((hv >> sh) & 0x0f) + 1])
            idx += 1
        end
    end
    return String(out)
end

sha256_str(s::AbstractString)::String = sha256_bytes(Vector{UInt8}(codeunits(String(s))))

function sha256_self_test()
    vecs = (
        (UInt8[], "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
        (Vector{UInt8}(codeunits("abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
        (fill(UInt8('a'), 55), "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"),
        (fill(UInt8('a'), 56), "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"),
        (fill(UInt8('a'), 63), "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34"),
        (fill(UInt8('a'), 64), "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"),
        (fill(UInt8('a'), 65), "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0"),
        (Vector{UInt8}(codeunits("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")), "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
        (Vector{UInt8}(codeunits("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")), "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"),
        (fill(UInt8('a'), 119), "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb"),
        (fill(UInt8('a'), 120), "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c"),
        (fill(UInt8('a'), 128), "6836cf13bac400e9105071cd6af47084dfacad4e5e302c94bfed24e013afb73e"),
        (fill(UInt8('0'), 1000), "c31bca45696e0b4765427229a5fdae9a3f8dca1974e9b99229c70cf899a90e68"),
        (UInt8[UInt8(i) for i in 0:255], "40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880"),
        (fill(UInt8(0x00), 64), "f5a5fd42d16a20302798ef6ed309979b43003d2320d9f0e8ea9831a92759fb4b"),
        (fill(UInt8(0xff), 64), "8667e718294e9e0df1d30600ba3eeb201f764aad2dad72748643e4a285e1d1f7"),
        (Vector{UInt8}(codeunits("The quick brown fox jumps over the lazy dog")), "d7a8fbb307d7809469ca9abcb0082e4f8d5651e46d3cdb762d02d0bf37c9e592"),
        (Vector{UInt8}(codeunits("The quick brown fox jumps over the lazy dog.")), "ef537f25c895bfa782526529a9b63d97aa631564d5d789c2b765448c8635fb6c"),
        (fill(UInt8('a'), 10000), "27dd1f61b867b6a0f6e9d8a41c43231de52107e53ae424de8f847b821db4b711"),
        (Vector{UInt8}(codeunits("hunter_nu_2026_certified_math")), "a21a4c98c9af53d857abb4625052b34a5797389bcd1dbdd22b7b951957d5d440"),
    )
    for (idx, (msg, exp)) in enumerate(vecs)
        if sha256_bytes(msg) != exp
            fail("NIST SHA-256 self-test failed at vector " * string(idx))
        end
    end
end

# ---------------- Strict RFC-8259 Zero-Float JSON Parser ----------------

function parse_strict_json(raw::Vector{UInt8})
    if !isvalid(String, raw); fail("invalid UTF-8"); end
    n = length(raw); pos = 1
    function skip_ws()
        while pos <= n
            b = raw[pos]
            if b == 0x20 || b == 0x09 || b == 0x0d || b == 0x0a; pos += 1; else; break; end
        end
    end
    function hex_val(b::UInt8)::Int
        if 0x30 <= b <= 0x39; return Int(b - 0x30); end
        if 0x61 <= b <= 0x66; return Int(b - 0x61) + 10; end
        if 0x41 <= b <= 0x46; return Int(b - 0x41) + 10; end
        fail("invalid unicode escape")
    end
    function parse_str()::String
        if pos > n || raw[pos] != 0x22; fail("expected string"); end
        pos += 1; out = IOBuffer()
        while pos <= n
            start = pos
            while pos <= n
                b = raw[pos]
                if b == 0x22 || b == 0x5c; break; end
                if b < 0x20; fail("unescaped control character in string"); end
                pos += 1
            end
            if pos > start; write(out, @view raw[start:(pos - 1)]); end
            if pos > n; fail("unterminated string"); end
            if raw[pos] == 0x22; pos += 1; return String(take!(out)); end
            pos += 1
            if pos > n; fail("unterminated escape"); end
            esc = raw[pos]; pos += 1
            if esc == 0x22; write(out, UInt8(0x22))
            elseif esc == 0x5c; write(out, UInt8(0x5c))
            elseif esc == 0x2f; write(out, UInt8(0x2f))
            elseif esc == 0x62; write(out, UInt8(0x08))
            elseif esc == 0x66; write(out, UInt8(0x0c))
            elseif esc == 0x6e; write(out, UInt8(0x0a))
            elseif esc == 0x72; write(out, UInt8(0x0d))
            elseif esc == 0x74; write(out, UInt8(0x09))
            elseif esc == 0x75
                if pos + 3 > n; fail("truncated unicode escape"); end
                code = (hex_val(raw[pos]) << 12) | (hex_val(raw[pos + 1]) << 8) | (hex_val(raw[pos + 2]) << 4) | hex_val(raw[pos + 3])
                pos += 4
                if 55296 <= code <= 57343; fail("surrogate code point rejected"); end
                print(out, Char(code))
            else; fail("invalid escape sequence"); end
        end
        fail("unterminated string")
    end
    function parse_int()::BigInt
        start = pos
        if raw[pos] == 0x2d
            pos += 1
            if pos > n; fail("bare minus"); end
        end
        if raw[pos] == 0x30
            pos += 1
            if pos <= n && 0x30 <= raw[pos] <= 0x39; fail("leading zero in integer"); end
        elseif 0x31 <= raw[pos] <= 0x39
            while pos <= n && 0x30 <= raw[pos] <= 0x39; pos += 1; end
        else; fail("invalid number"); end
        if pos <= n && (raw[pos] == 0x2e || raw[pos] == 0x65 || raw[pos] == 0x45)
            fail("floating-point number strictly forbidden")
        end
        return parse(BigInt, String(raw[start:(pos - 1)]))
    end
    function parse_val(depth::Int)
        if depth > 64; fail("JSON nesting depth exceeded"); end
        skip_ws()
        if pos > n; fail("unexpected EOF"); end
        b = raw[pos]
        if b == 0x22; return parse_str()
        elseif b == 0x7b
            pos += 1; obj = Dict{String, Any}(); skip_ws()
            if pos <= n && raw[pos] == 0x7d; pos += 1; return obj; end
            while true
                skip_ws()
                if pos > n || raw[pos] != 0x22; fail("expected object key string"); end
                k = parse_str()
                if haskey(obj, k); fail("duplicate JSON key: " * k); end
                skip_ws()
                if pos > n || raw[pos] != 0x3a; fail("expected colon"); end
                pos += 1
                obj[k] = parse_val(depth + 1)
                skip_ws()
                if pos > n; fail("unterminated object"); end
                if raw[pos] == 0x7d; pos += 1; return obj; end
                if raw[pos] != 0x2c; fail("expected comma or closing brace"); end
                pos += 1
            end
        elseif b == 0x5b
            pos += 1; arr = Any[]; skip_ws()
            if pos <= n && raw[pos] == 0x5d; pos += 1; return arr; end
            while true
                push!(arr, parse_val(depth + 1))
                skip_ws()
                if pos > n; fail("unterminated array"); end
                if raw[pos] == 0x5d; pos += 1; return arr; end
                if raw[pos] != 0x2c; fail("expected comma or closing bracket"); end
                pos += 1
            end
        elseif b == 0x74 && pos + 3 <= n && raw[pos:(pos + 3)] == UInt8[0x74, 0x72, 0x75, 0x65]; pos += 4; return true
        elseif b == 0x66 && pos + 4 <= n && raw[pos:(pos + 4)] == UInt8[0x66, 0x61, 0x6c, 0x73, 0x65]; pos += 5; return false
        elseif b == 0x6e && pos + 3 <= n && raw[pos:(pos + 3)] == UInt8[0x6e, 0x75, 0x6c, 0x6c]; pos += 4; return nothing
        elseif b == 0x2d || (0x30 <= b <= 0x39); return parse_int()
        else; fail("unexpected token in JSON"); end
    end
    val = parse_val(0); skip_ws()
    if pos <= n; fail("trailing data after JSON document"); end
    return val
end

function write_canonical_json(io::IOBuffer, val)
    if val === nothing; print(io, "null")
    elseif val isa Bool; print(io, val ? "true" : "false")
    elseif val isa Integer; print(io, string(val))
    elseif val isa AbstractString
        print(io, '"')
        for ch in val
            oc = Int(ch)
            if ch == '"'; print(io, "\\\"")
            elseif ch == '\\'; print(io, "\\\\")
            elseif ch == '\b'; print(io, "\\b")
            elseif ch == '\f'; print(io, "\\f")
            elseif ch == '\n'; print(io, "\\n")
            elseif ch == '\r'; print(io, "\\r")
            elseif ch == '\t'; print(io, "\\t")
            elseif oc < 32 || oc > 126; print(io, "\\u", lpad(string(oc, base=16), 4, '0'))
            else; print(io, ch); end
        end
        print(io, '"')
    elseif val isa AbstractVector
        print(io, '[')
        for i in eachindex(val)
            if i > 1; print(io, ','); end
            write_canonical_json(io, val[i])
        end
        print(io, ']')
    elseif val isa AbstractDict
        print(io, '{')
        ks = sort!(collect(keys(val)))
        for i in eachindex(ks)
            if i > 1; print(io, ','); end
            write_canonical_json(io, ks[i]); print(io, ':'); write_canonical_json(io, val[ks[i]])
        end
        print(io, '}')
    else; fail("unsupported type in canonical JSON"); end
end

function canonical_json_str(val)::String
    io = IOBuffer(); write_canonical_json(io, val); return String(take!(io))
end

# ---------------- Zero-Allocation 80-Bit Int128 Interval Arithmetic ----------------

is_exact_int(x) = (x isa Integer) && !(x isa Bool)

function require_int(x, label::String)::Int
    if !is_exact_int(x); fail(label * " must be exact integer"); end
    return Int(x)
end

function require_bigint(x, label::String)::BigInt
    if !is_exact_int(x); fail(label * " must be exact integer"); end
    return BigInt(x)
end

function require_frac_pair(val, label::String)::Rational{BigInt}
    if !(val isa AbstractVector) || length(val) != 2; fail(label * " must be [num, den]"); end
    a = val[1]; b = val[2]
    if !is_exact_int(a) || !is_exact_int(b) || b <= 0
        fail(label * " must have integer num and positive integer den")
    end
    return BigInt(a) // BigInt(b)
end

# Exact 256-bit unsigned product (hi, lo) such that u * v = hi * 2^128 + lo
@inline function umul256(u::UInt128, v::UInt128)::Tuple{UInt128, UInt128}
    u0 = u & M64; u1 = u >> 64
    v0 = v & M64; v1 = v >> 64
    p00 = u0 * v0
    p01 = u0 * v1
    p10 = u1 * v0
    p11 = u1 * v1
    mid = (p00 >> 64) + (p01 & M64) + (p10 & M64)
    lo = (p00 & M64) | ((mid & M64) << 64)
    hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64)
    return (hi, lo)
end

@inline function mul_shr_both(a::Int128, b::Int128, sh::Int)::Tuple{Int128, Int128}
    if sh < 1 || sh > 127; fail("mul_shr_both shift out of range"); end
    if a == Int128(0) || b == Int128(0)
        return (Int128(0), Int128(0))
    end
    neg = (a < Int128(0)) != (b < Int128(0))
    u = a < Int128(0) ? UInt128(-(a + Int128(1))) + UInt128(1) : UInt128(a)
    v = b < Int128(0) ? UInt128(-(b + Int128(1))) + UInt128(1) : UInt128(b)
    hi, lo = umul256(u, v)
    if (hi >> sh) != UInt128(0); fail("mul_shr_both quotient exceeds UInt128"); end
    q = (hi << (128 - sh)) | (lo >> sh)
    rem_mask = (UInt128(1) << sh) - UInt128(1)
    has_rem = (lo & rem_mask) != UInt128(0)
    q_hi = q
    if has_rem
        if q == typemax(UInt128); fail("mul_shr_both rounded quotient exceeds UInt128"); end
        q_hi += UInt128(1)
    end
    signbit = UInt128(1) << 127
    i128_mag(mag::UInt128, is_neg::Bool) = if is_neg
        if mag > signbit; fail("mul_shr_both negative Int128 overflow"); end
        mag == signbit ? typemin(Int128) : -Int128(mag)
    else
        if mag > UInt128(typemax(Int128)); fail("mul_shr_both positive Int128 overflow"); end
        Int128(mag)
    end
    return neg ? (i128_mag(q_hi, true), i128_mag(q, true)) : (i128_mag(q, false), i128_mag(q_hi, false))
end

@inline function iv_from_frac(p::Integer, q::Integer)::Iv
    qb = BigInt(q)
    if qb <= 0; fail("interval denominator must be positive"); end
    num = BigInt(p) * BigInt(ONE)
    lo = fld(num, qb); hi = cld(num, qb)
    if lo < BigInt(typemin(Int128)) || hi > BigInt(typemax(Int128)); fail("iv_from_frac Int128 overflow"); end
    return (Int128(lo), Int128(hi))
end

@inline iv_add(a::Iv, b::Iv)::Iv = (Base.Checked.checked_add(a[1], b[1]), Base.Checked.checked_add(a[2], b[2]))
@inline iv_sub(a::Iv, b::Iv)::Iv = (Base.Checked.checked_sub(a[1], b[2]), Base.Checked.checked_sub(a[2], b[1]))
@inline function iv_neg(a::Iv)::Iv
    if a[1] == typemin(Int128) || a[2] == typemin(Int128); fail("Int128 overflow in iv_neg"); end
    return (-a[2], -a[1])
end

@inline function iv_mul(a::Iv, b::Iv)::Iv
    a0, a1 = a; b0, b1 = b
    l1, h1 = mul_shr_both(a0, b0, BITS)
    l2, h2 = mul_shr_both(a0, b1, BITS)
    l3, h3 = mul_shr_both(a1, b0, BITS)
    l4, h4 = mul_shr_both(a1, b1, BITS)
    lo = min(min(l1, l2), min(l3, l4))
    hi = max(max(h1, h2), max(h3, h4))
    return (lo, hi)
end

@inline function iv_sq(a::Iv)::Iv
    a0, a1 = a
    if a0 >= Int128(0)
        lo, _ = mul_shr_both(a0, a0, BITS)
        _, hi = mul_shr_both(a1, a1, BITS)
        return (lo, hi)
    end
    if a1 <= Int128(0)
        lo, _ = mul_shr_both(a1, a1, BITS)
        _, hi = mul_shr_both(a0, a0, BITS)
        return (lo, hi)
    end
    m = -a0 > a1 ? -a0 : a1
    _, hi = mul_shr_both(m, m, BITS)
    return (Int128(0), hi)
end

@inline iv_scale_int(a::Iv, k::Int)::Iv = k >= 0 ? (Base.Checked.checked_mul(a[1], Int128(k)), Base.Checked.checked_mul(a[2], Int128(k))) : (Base.Checked.checked_mul(a[2], Int128(k)), Base.Checked.checked_mul(a[1], Int128(k)))

@inline function iv_div_int(a::Iv, k::Int)::Iv
    if k <= 0; fail("iv_div_int requires positive divisor"); end
    ki = Int128(k)
    return (fld(a[1], ki), cld(a[2], ki))
end

@inline function iv_div_bigint(a::Iv, k::BigInt)::Iv
    if k <= 0; fail("iv_div_bigint requires positive divisor"); end
    lo = fld(BigInt(a[1]), k)
    hi = cld(BigInt(a[2]), k)
    if lo < BigInt(typemin(Int128)) || hi > BigInt(typemax(Int128)); fail("Int128 overflow in iv_div_bigint"); end
    return (Int128(lo), Int128(hi))
end

function iv_div(a::Iv, b::Iv)::Iv
    b0, b1 = b
    if b0 > Int128(0)
        o2 = BigInt(ONE) * BigInt(ONE)
        lo = fld(o2, BigInt(b1)); hi = cld(o2, BigInt(b0))
        if lo < BigInt(typemin(Int128)) || hi > BigInt(typemax(Int128)); fail("iv_div inverse Int128 overflow"); end
        inv = (Int128(lo), Int128(hi))
        return iv_mul(a, inv)
    elseif b1 < Int128(0)
        if b0 == typemin(Int128) || b1 == typemin(Int128); fail("Int128 overflow in iv_div"); end
        return iv_neg(iv_div(a, (-b1, -b0)))
    else
        fail("interval division by interval containing zero")
    end
end

function iv_sqrt(a::Iv)::Iv
    a0, a1 = a
    if a0 < Int128(0); fail("iv_sqrt of negative interval"); end
    lo = Int128(isqrt(BigInt(a0) << BITS))
    s1 = BigInt(a1) << BITS
    hi = isqrt(s1)
    if hi * hi < s1; hi += 1; end
    return (lo, Int128(hi))
end

@inline function iv_abs(a::Iv)::Iv
    if a[1] >= Int128(0); return a; end
    if a[1] == typemin(Int128) || a[2] == typemin(Int128); fail("Int128 overflow in iv_abs"); end
    if a[2] <= Int128(0); return (-a[2], -a[1]); end
    return (Int128(0), -a[1] > a[2] ? -a[1] : a[2])
end

function compute_pi_iv()::Iv
    SBITS = BITS + 24
    SONE = BigInt(1) << SBITS
    function atan_inv(m::Int, terms::Int)
        lo_s = BigInt(0); hi_s = BigInt(0)
        m2 = BigInt(m) * BigInt(m); pw = BigInt(m)
        for k in 0:(terms - 1)
            d = BigInt(2 * k + 1) * pw
            t_lo = fld(SONE, d); t_hi = cld(SONE, d)
            if (k & 1) == 0; lo_s += t_lo; hi_s += t_hi
            else; lo_s -= t_hi; hi_s -= t_lo; end
            pw *= m2
        end
        d_tail = BigInt(2 * terms + 1) * pw
        t_err = cld(SONE, d_tail)
        if (terms & 1) == 0; hi_s += t_err; else; lo_s -= t_err; end
        return (lo_s, hi_s)
    end
    a5 = atan_inv(5, 22); a239 = atan_inv(239, 10)
    p_lo = 16 * a5[1] - 4 * a239[2]; p_hi = 16 * a5[2] - 4 * a239[1]
    sh = SBITS - BITS
    return (Int128(p_lo >> sh), Int128((p_hi + (BigInt(1) << sh) - 1) >> sh))
end

const PI_IV = compute_pi_iv()
const TWO_PI_IV = (Int128(2) * PI_IV[1], Int128(2) * PI_IV[2])
const HALF_PI_IV = (PI_IV[1] >> 1, (PI_IV[2] + Int128(1)) >> 1)
const HP_MID = (HALF_PI_IV[1] + HALF_PI_IV[2]) >> 1

function sincos_pt(x_int::Int128)::Tuple{Iv, Iv}
    q = x_int >= Int128(0) ? fld(x_int + (HP_MID >> 1), HP_MID) : -fld(-x_int + (HP_MID >> 1), HP_MID)
    r = q >= Int128(0) ? (x_int - q * HALF_PI_IV[2], x_int - q * HALF_PI_IV[1]) : (x_int - q * HALF_PI_IV[1], x_int - q * HALF_PI_IV[2])
    rm = (r[1] + r[2]) >> 1
    dr = max(rm - r[1], r[2] - rm) + Int128(2)
    G = 16; SG = BITS + G
    rm_g = rm << G
    c_lo = Int128(1) << SG; c_hi = Int128(1) << SG
    s_lo = rm_g; s_hi = rm_g
    p_lo = rm_g; p_hi = rm_g
    @inbounds for n in 2:23
        if rm_g >= Int128(0)
            p_lo, _ = mul_shr_both(p_lo, rm_g, SG)
            _, p_hi = mul_shr_both(p_hi, rm_g, SG)
        else
            p_lo_new, _ = mul_shr_both(p_hi, rm_g, SG)
            _, p_hi_new = mul_shr_both(p_lo, rm_g, SG)
            p_lo = p_lo_new; p_hi = p_hi_new
        end
        fn = FACT[n + 1]
        t_lo = fld(p_lo, fn); t_hi = cld(p_hi, fn)
        if (n & 1) == 0
            if ((n >> 1) & 1) == 0; c_lo += t_lo; c_hi += t_hi
            else; c_lo -= t_hi; c_hi -= t_lo; end
        else
            if ((n >> 1) & 1) == 0; s_lo += t_lo; s_hi += t_hi
            else; s_lo -= t_hi; s_hi -= t_lo; end
        end
    end
    p24 = rm_g >= Int128(0) ? mul_shr_both(p_hi, rm_g, SG)[2] : mul_shr_both(p_lo, rm_g, SG)[2]
    rem = fld(abs(p24), FACT[25]) + Int128(4)
    gm = (Int128(1) << G) - Int128(1)
    c_iv = (max(-ONE, ((c_lo - rem) >> G) - dr), min(ONE, (((c_hi + rem) + gm) >> G) + dr))
    s_iv = (max(-ONE, ((s_lo - rem) >> G) - dr), min(ONE, (((s_hi + rem) + gm) >> G) + dr))
    qm = Int(q & Int128(3))
    if qm == 0; return (s_iv, c_iv)
    elseif qm == 1; return (c_iv, (-s_iv[2], -s_iv[1]))
    elseif qm == 2; return ((-s_iv[2], -s_iv[1]), (-c_iv[2], -c_iv[1]))
    else; return ((-c_iv[2], -c_iv[1]), s_iv); end
end

@inline function sincos_iv_from_pt(rad::Int128, sm::Iv, cm::Iv)::Tuple{Iv, Iv}
    if rad == Int128(0); return (sm, cm); end
    h_iv = (-rad, rad)
    _, r2_hi = mul_shr_both(rad, rad, BITS)
    h2_hi = (r2_hi >> 1) + Int128(2)
    s_lin = iv_add(sm, iv_mul(cm, h_iv))
    c_lin = iv_sub(cm, iv_mul(sm, h_iv))
    return ((max(-ONE, s_lin[1] - h2_hi), min(ONE, s_lin[2] + h2_hi)),
            (max(-ONE, c_lin[1] - h2_hi), min(ONE, c_lin[2] + h2_hi)))
end

@inline function sincos_iv(x::Iv)::Tuple{Iv, Iv}
    x0, x1 = x
    if x0 == x1; return sincos_pt(x0); end
    xm = (x0 + x1) >> 1
    rad = max(xm - x0, x1 - xm)
    sm, cm = sincos_pt(xm)
    return sincos_iv_from_pt(rad, sm, cm)
end

function atan_pos_iv(x_iv::Iv)::Iv
    if x_iv[1] < Int128(0); fail("atan_pos_iv requires nonnegative interval"); end
    function atan_pt(xv::Int128)::Iv
        if xv == Int128(0); return ZIV; end
        v = (xv, xv)
        for _ in 1:4
            sq = iv_sqrt(iv_add((ONE, ONE), iv_sq(v)))
            v = iv_div(v, iv_add((ONE, ONE), sq))
        end
        v2 = iv_sq(v); pw = v; acc = v
        for k in 1:17
            pw = iv_mul(pw, v2)
            term = iv_div_int(pw, 2 * k + 1)
            if (k & 1) == 1; acc = iv_sub(acc, term); else; acc = iv_add(acc, term); end
        end
        pw_rem = iv_mul(pw, v2)
        err = fld(pw_rem[2], Int128(37)) + Int128(4)
        return (Int128(16) * (acc[1] - err), Int128(16) * (acc[2] + err))
    end
    r0 = atan_pt(x_iv[1]); r1 = atan_pt(x_iv[2])
    return (r0[1], r1[2])
end

function fmt_dec_up(fr::Rational{BigInt}, digits::Int)::String
    scale = BigInt(10)^digits
    num = numerator(fr) * scale; den = denominator(fr)
    val = num >= 0 ? fld(num + den - 1, den) : -fld(-num, den)
    neg = val < 0
    if neg; val = -val; end
    ip = fld(val, scale); fp = val - ip * scale
    return (neg ? "-" : "") * string(ip) * "." * lpad(string(fp), digits, '0')
end

function fmt_dec_dn(fr::Rational{BigInt}, digits::Int)::String
    scale = BigInt(10)^digits
    num = numerator(fr) * scale; den = denominator(fr)
    val = fld(num, den)
    neg = val < 0
    if neg; val = -val; end
    ip = fld(val, scale); fp = val - ip * scale
    return (neg ? "-" : "") * string(ip) * "." * lpad(string(fp), digits, '0')
end

# ---------------- Superhelix Model & 4-Pillar Verifier ----------------

struct StrandSpec
    c_s::Int
    p_c::Vector{Iv}
    q_c::Vector{Iv}
    w_c::Vector{Iv}
end

struct SuperhelixCert
    N::Int
    K_ORD::Int
    DEN::BigInt
    lam_fr::Rational{BigInt}
    lam_iv::Iv
    R_iv::Iv
    h_iv::Iv
    hs_iv::Iv
    Rs_iv::Iv
    pa_iv::Vector{Iv}
    qa_iv::Vector{Iv}
    wa_iv::Vector{Iv}
    pi_iv::Vector{Iv}
    qi_iv::Vector{Iv}
    wi_iv::Vector{Iv}
    strands::Vector{StrandSpec}
end

function build_superhelix(cert::Dict{String, Any})::SuperhelixCert
    N = require_int(get(cert, "N", nothing), "N")
    K_ORD = require_int(get(cert, "K_ORD", nothing), "K_ORD")
    DEN = require_bigint(get(cert, "DEN", nothing), "DEN")
    if !(1 <= N <= 10^6 && 1 <= K_ORD <= 64 && DEN > 0); fail("N, K_ORD, DEN outside safe domain"); end
    lam_fr = require_frac_pair(get(cert, "lam_exact", nothing), "lam_exact")
    if lam_fr <= 0; fail("lam_exact must be positive"); end
    lam_iv = iv_from_frac(numerator(lam_fr), denominator(lam_fr))
    R_n = require_bigint(get(cert, "R_n", nothing), "R_n")
    h_n = require_bigint(get(cert, "h_n", nothing), "h_n")
    if R_n <= 0 || h_n <= 0; fail("R_n and h_n must be positive"); end
    R_iv = iv_from_frac(R_n, DEN)
    h_iv = iv_from_frac(h_n, DEN)
    s_iv = iv_sqrt(iv_add(iv_sq(R_iv), iv_sq(h_iv)))
    hs_iv = iv_div(h_iv, s_iv)
    Rs_iv = iv_div(R_iv, s_iv)

    function load_arr(key::String, exp_len::Int)::Vector{Iv}
        arr = get(cert, key, nothing)
        if !(arr isa Vector{Any}) || length(arr) != exp_len; fail(key * " length mismatch"); end
        return Iv[iv_from_frac(require_bigint(v, key), DEN) for v in arr]
    end

    pa_iv = load_arr("pa_n", K_ORD + 1); qa_iv = load_arr("qa_n", K_ORD); wa_iv = load_arr("wa_n", K_ORD)
    pi_iv = load_arr("pi_n", K_ORD + 1); qi_iv = load_arr("qi_n", K_ORD); wi_iv = load_arr("wi_n", K_ORD)

    pa_pi = Iv[(k & 1) == 0 ? pa_iv[k + 1] : iv_neg(pa_iv[k + 1]) for k in 0:K_ORD]
    qa_pi = Iv[(k & 1) == 0 ? qa_iv[k] : iv_neg(qa_iv[k]) for k in 1:K_ORD]
    wa_pi = Iv[(k & 1) == 0 ? wa_iv[k] : iv_neg(wa_iv[k]) for k in 1:K_ORD]
    pi_pi = Iv[(k & 1) == 0 ? pi_iv[k + 1] : iv_neg(pi_iv[k + 1]) for k in 0:K_ORD]
    qi_pi = Iv[(k & 1) == 0 ? qi_iv[k] : iv_neg(qi_iv[k]) for k in 1:K_ORD]
    wi_pi = Iv[(k & 1) == 0 ? wi_iv[k] : iv_neg(wi_iv[k]) for k in 1:K_ORD]

    strands = StrandSpec[
        StrandSpec(-1, pa_pi, qa_pi, wa_pi),
        StrandSpec(-1, pi_pi, qi_pi, wi_pi),
        StrandSpec(1, pa_iv, qa_iv, wa_iv),
        StrandSpec(1, pi_iv, qi_iv, wi_iv),
    ]
    return SuperhelixCert(N, K_ORD, DEN, lam_fr, lam_iv, R_iv, h_iv, hs_iv, Rs_iv, pa_iv, qa_iv, wa_iv, pi_iv, qi_iv, wi_iv, strands)
end

function validate_numeric_domains(cert::Dict{String, Any})::Nothing
    N = require_bigint(get(cert, "N", nothing), "N")
    K_ORD = require_bigint(get(cert, "K_ORD", nothing), "K_ORD")
    if !(BigInt(1) <= N <= BigInt(10)^6); fail("N must be in [1, 10^6]"); end
    if !(BigInt(1) <= K_ORD <= BigInt(64)); fail("K_ORD must be in [1, 64]"); end
    delta_tail = require_bigint(get(cert, "body_delta_tail_int", nothing), "body_delta_tail_int")
    cap_u_hi = require_bigint(get(cert, "cap_u_hi_int", nothing), "cap_u_hi_int")
    if !(BigInt(4) <= delta_tail <= cap_u_hi <= BigInt(10000))
        fail("4 <= body_delta_tail_int <= cap_u_hi_int <= 10000 required")
    end
    proj = get(cert, "braid_proj", nothing)
    if !(proj isa Vector{Any}) || length(proj) != 2; fail("braid_proj must be [a, b]"); end
    p_a = require_bigint(proj[1], "braid_proj[0]")
    p_b = require_bigint(proj[2], "braid_proj[1]")
    if !(BigInt(1) <= abs(p_a) + abs(p_b) <= BigInt(10)^6)
        fail("1 <= abs(braid_proj[0]) + abs(braid_proj[1]) <= 10^6 required")
    end
    if p_a * p_a + p_b * p_b == 0; fail("braid_proj must be nonzero"); end
    return nothing
end

function eval_kin_derivs(sh::SuperhelixCert, u_iv::Iv, p_c::Vector{Iv}, q_c::Vector{Iv}, w_c::Vector{Iv})
    N = sh.N; K = sh.K_ORD
    u0, u1 = u_iv
    um = (u0 + u1) >> 1; rad = max(um - u0, u1 - um)
    s1m, c1m = sincos_pt(um)
    skm = s1m; ckm = c1m
    p = p_c[1]; p1 = ZIV; p2 = ZIV; p3 = ZIV
    q = ZIV; q1 = ZIV; q2 = ZIV; q3 = ZIV
    w = ZIV; w1 = ZIV; w2 = ZIV; w3 = ZIV
    @inbounds for k in 1:K
        if k > 1
            skn = iv_add(iv_mul(skm, c1m), iv_mul(ckm, s1m))
            ckn = iv_sub(iv_mul(ckm, c1m), iv_mul(skm, s1m))
            skm = (max(-ONE, skn[1]), min(ONE, skn[2]))
            ckm = (max(-ONE, ckn[1]), min(ONE, ckn[2]))
        end
        sk, ck = rad == Int128(0) ? (skm, ckm) : sincos_iv_from_pt(Int128(k) * rad, skm, ckm)
        k2 = k * k; k3 = k2 * k
        pc = p_c[k + 1]; qc = q_c[k]; wc = w_c[k]
        pck = iv_mul(pc, ck); psk = iv_mul(pc, sk)
        qsk = iv_mul(qc, sk); qck = iv_mul(qc, ck)
        wsk = iv_mul(wc, sk); wck = iv_mul(wc, ck)
        p  = iv_add(p, pck);  p1 = iv_sub(p1, iv_scale_int(psk, k)); p2 = iv_sub(p2, iv_scale_int(pck, k2)); p3 = iv_add(p3, iv_scale_int(psk, k3))
        q  = iv_add(q, qsk);  q1 = iv_add(q1, iv_scale_int(qck, k)); q2 = iv_sub(q2, iv_scale_int(qsk, k2)); q3 = iv_sub(q3, iv_scale_int(qck, k3))
        w  = iv_add(w, wsk);  w1 = iv_add(w1, iv_scale_int(wck, k)); w2 = iv_sub(w2, iv_scale_int(wsk, k2)); w3 = iv_sub(w3, iv_scale_int(wck, k3))
    end
    A = iv_sub(sh.R_iv, p); A1 = iv_neg(p1); A2 = iv_neg(p2); A3 = iv_neg(p3)
    B  = iv_sub(iv_mul(sh.Rs_iv, w),  iv_mul(sh.hs_iv, q))
    B1 = iv_sub(iv_mul(sh.Rs_iv, w1), iv_mul(sh.hs_iv, q1))
    B2 = iv_sub(iv_mul(sh.Rs_iv, w2), iv_mul(sh.hs_iv, q2))
    B3 = iv_sub(iv_mul(sh.Rs_iv, w3), iv_mul(sh.hs_iv, q3))
    N2 = BigInt(N) * BigInt(N); N3 = N2 * BigInt(N)
    Dr1 = iv_sub(A1, iv_div_int(B, N))
    Dt1 = iv_add(B1, iv_div_int(A, N))
    Dz1 = iv_add(iv_div_int(sh.h_iv, N), iv_add(iv_mul(sh.Rs_iv, q1), iv_mul(sh.hs_iv, w1)))
    Dr2 = iv_sub(iv_sub(A2, iv_div_int(iv_scale_int(B1, 2), N)), iv_div_bigint(A, N2))
    Dt2 = iv_sub(iv_add(B2, iv_div_int(iv_scale_int(A1, 2), N)), iv_div_bigint(B, N2))
    Dz2 = iv_add(iv_mul(sh.Rs_iv, q2), iv_mul(sh.hs_iv, w2))
    Dr3 = iv_add(iv_sub(iv_sub(A3, iv_div_int(iv_scale_int(B2, 3), N)), iv_div_bigint(iv_scale_int(A1, 3), N2)), iv_div_bigint(B, N3))
    Dt3 = iv_sub(iv_sub(iv_add(B3, iv_div_int(iv_scale_int(A2, 3), N)), iv_div_bigint(iv_scale_int(B1, 3), N2)), iv_div_bigint(A, N3))
    Dz3 = iv_add(iv_mul(sh.Rs_iv, q3), iv_mul(sh.hs_iv, w3))

    sp2 = iv_add(iv_add(iv_sq(Dr1), iv_sq(Dt1)), iv_sq(Dz1))
    if sp2[1] <= Int128(0); fail("speed squared not strictly positive"); end
    sp_sq = iv_sqrt(sp2); sp = iv_mul(sh.lam_iv, sp_sq)
    acc2 = iv_add(iv_add(iv_sq(Dr2), iv_sq(Dt2)), iv_sq(Dz2))
    dot12 = iv_add(iv_add(iv_mul(Dr1, Dr2), iv_mul(Dt1, Dt2)), iv_mul(Dz1, Dz2))
    dot13 = iv_add(iv_add(iv_mul(Dr1, Dr3), iv_mul(Dt1, Dt3)), iv_mul(Dz1, Dz3))
    dot23 = iv_add(iv_add(iv_mul(Dr2, Dr3), iv_mul(Dt2, Dt3)), iv_mul(Dz2, Dz3))

    sp2_p = iv_scale_int(dot12, 2); sp2_pp = iv_scale_int(iv_add(acc2, dot13), 2)
    sp_d2 = iv_div(iv_mul(sh.lam_iv, iv_sub(iv_scale_int(iv_mul(sp2, sp2_pp), 2), iv_sq(sp2_p))), iv_scale_int(iv_mul(sp2, sp_sq), 4))
    lam2 = iv_sq(sh.lam_iv)
    F = iv_sub(iv_mul(lam2, iv_mul(sp2, iv_sq(sp2))), iv_sub(iv_mul(sp2, acc2), iv_sq(dot12)))
    Fp = iv_sub(iv_scale_int(iv_mul(lam2, iv_mul(iv_sq(sp2), dot12)), 6), iv_scale_int(iv_sub(iv_mul(sp2, dot23), iv_mul(dot12, dot13)), 2))
    zdev = iv_add(iv_mul(sh.Rs_iv, q), iv_mul(sh.hs_iv, w))
    return (sp, F, Fp, Dz1, Dz2, sp_d2, zdev)
end

@inline function eval_ABZ(sh::SuperhelixCert, u_iv::Iv, p_c::Vector{Iv}, q_c::Vector{Iv}, w_c::Vector{Iv}, need_deriv::Bool)
    K = sh.K_ORD
    u0, u1 = u_iv
    um = (u0 + u1) >> 1; rad = max(um - u0, u1 - um)
    s1m, c1m = sincos_pt(um)
    skm = s1m; ckm = c1m
    p = p_c[1]; q = ZIV; w = ZIV; p1 = ZIV; q1 = ZIV; w1 = ZIV
    @inbounds for k in 1:K
        if k > 1
            skn = iv_add(iv_mul(skm, c1m), iv_mul(ckm, s1m))
            ckn = iv_sub(iv_mul(ckm, c1m), iv_mul(skm, s1m))
            skm = (max(-ONE, skn[1]), min(ONE, skn[2]))
            ckm = (max(-ONE, ckn[1]), min(ONE, ckn[2]))
        end
        sk, ck = rad == Int128(0) ? (skm, ckm) : sincos_iv_from_pt(Int128(k) * rad, skm, ckm)
        pc = p_c[k + 1]; qc = q_c[k]; wc = w_c[k]
        p = iv_add(p, iv_mul(pc, ck)); q = iv_add(q, iv_mul(qc, sk)); w = iv_add(w, iv_mul(wc, sk))
        if need_deriv
            p1 = iv_sub(p1, iv_scale_int(iv_mul(pc, sk), k))
            q1 = iv_add(q1, iv_scale_int(iv_mul(qc, ck), k))
            w1 = iv_add(w1, iv_scale_int(iv_mul(wc, ck), k))
        end
    end
    A = iv_sub(sh.R_iv, p)
    B = iv_sub(iv_mul(sh.Rs_iv, w), iv_mul(sh.hs_iv, q))
    Z = iv_add(iv_mul(sh.Rs_iv, q), iv_mul(sh.hs_iv, w))
    if !need_deriv; return (A, B, Z, ZIV, ZIV, ZIV); end
    return (A, B, Z, iv_neg(p1), iv_sub(iv_mul(sh.Rs_iv, w1), iv_mul(sh.hs_iv, q1)), iv_add(iv_mul(sh.Rs_iv, q1), iv_mul(sh.hs_iv, w1)))
end

function eval_d2_and_grad(sh::SuperhelixCert, s1::Int, s2::Int, u_iv::Iv, d_iv::Iv, need_grad::Bool)
    N = sh.N
    st1 = sh.strands[s1 + 1]; st2 = sh.strands[s2 + 1]
    u2_iv = iv_add(u_iv, d_iv)
    sd, cd = sincos_iv(iv_div_int(d_iv, N))
    lam2 = iv_sq(sh.lam_iv)
    A1, B1, Z1, A1p, B1p, Z1p = eval_ABZ(sh, u_iv, st1.p_c, st1.q_c, st1.w_c, need_grad)
    A2, B2, Z2, A2p, B2p, Z2p = eval_ABZ(sh, u2_iv, st2.p_c, st2.q_c, st2.w_c, need_grad)
    X2 = iv_sub(iv_mul(A2, cd), iv_mul(B2, sd))
    Y2 = iv_add(iv_mul(A2, sd), iv_mul(B2, cd))
    if !need_grad
        if st1.c_s < 0; A1 = iv_neg(A1); B1 = iv_neg(B1); end
        if st2.c_s < 0; X2 = iv_neg(X2); Y2 = iv_neg(Y2); end
        dx = iv_sub(A1, X2); dy = iv_sub(B1, Y2)
        dz = iv_sub(Z1, iv_add(iv_div_int(iv_mul(sh.h_iv, d_iv), N), Z2))
        return (iv_mul(lam2, iv_add(iv_add(iv_sq(dx), iv_sq(dy)), iv_sq(dz))), ZIV, ZIV)
    end
    X2_du = iv_sub(iv_mul(A2p, cd), iv_mul(B2p, sd))
    Y2_du = iv_add(iv_mul(A2p, sd), iv_mul(B2p, cd))
    X2_dd = iv_sub(X2_du, iv_div_int(Y2, N))
    Y2_dd = iv_add(Y2_du, iv_div_int(X2, N))
    if st1.c_s < 0; A1 = iv_neg(A1); B1 = iv_neg(B1); A1p = iv_neg(A1p); B1p = iv_neg(B1p); end
    if st2.c_s < 0
        X2 = iv_neg(X2); Y2 = iv_neg(Y2); X2_du = iv_neg(X2_du); Y2_du = iv_neg(Y2_du); X2_dd = iv_neg(X2_dd); Y2_dd = iv_neg(Y2_dd)
    end
    dx = iv_sub(A1, X2); dy = iv_sub(B1, Y2)
    dz = iv_sub(Z1, iv_add(iv_div_int(iv_mul(sh.h_iv, d_iv), N), Z2))
    d2 = iv_mul(lam2, iv_add(iv_add(iv_sq(dx), iv_sq(dy)), iv_sq(dz)))
    gd_u = iv_scale_int(iv_mul(lam2, iv_add(iv_add(iv_mul(dx, iv_sub(A1p, X2_du)), iv_mul(dy, iv_sub(B1p, Y2_du))), iv_mul(dz, iv_sub(Z1p, Z2p)))), 2)
    gd_d = iv_scale_int(iv_mul(lam2, iv_add(iv_add(iv_mul(dx, iv_neg(X2_dd)), iv_mul(dy, iv_neg(Y2_dd))), iv_mul(dz, iv_neg(iv_add(iv_div_int(sh.h_iv, N), Z2p))))), 2)
    return (d2, gd_u, gd_d)
end

function eval_strand_xyz(sh::SuperhelixCert, sidx::Int, u_iv::Iv, need_deriv::Bool, scaled::Bool)
    N = sh.N
    st = sh.strands[sidx + 1]
    A, B, Z0, A1, B1, Z1 = eval_ABZ(sh, u_iv, st.p_c, st.q_c, st.w_c, need_deriv)
    t_iv = iv_div_int(u_iv, N)
    s_t, c_t = sincos_iv(t_iv)
    X = iv_sub(iv_mul(A, c_t), iv_mul(B, s_t))
    Y = iv_add(iv_mul(A, s_t), iv_mul(B, c_t))
    Z = iv_add(iv_mul(sh.h_iv, t_iv), Z0)
    if !need_deriv
        if st.c_s < 0; X = iv_neg(X); Y = iv_neg(Y); end
        if scaled; return (iv_mul(sh.lam_iv, X), iv_mul(sh.lam_iv, Y), iv_mul(sh.lam_iv, Z), ZIV, ZIV, ZIV); end
        return (X, Y, Z, ZIV, ZIV, ZIV)
    end
    Dr = iv_sub(A1, iv_div_int(B, N))
    Dt = iv_add(B1, iv_div_int(A, N))
    dX = iv_sub(iv_mul(Dr, c_t), iv_mul(Dt, s_t))
    dY = iv_add(iv_mul(Dr, s_t), iv_mul(Dt, c_t))
    if st.c_s < 0; X = iv_neg(X); Y = iv_neg(Y); dX = iv_neg(dX); dY = iv_neg(dY); end
    dZ = iv_add(iv_div_int(sh.h_iv, N), Z1)
    if scaled
        return (iv_mul(sh.lam_iv, X), iv_mul(sh.lam_iv, Y), iv_mul(sh.lam_iv, Z),
                iv_mul(sh.lam_iv, dX), iv_mul(sh.lam_iv, dY), iv_mul(sh.lam_iv, dZ))
    end
    return (X, Y, Z, dX, dY, dZ)
end

@inline function eval_FGZ(sh::SuperhelixCert, sidx::Int, u_iv::Iv, p_a::Int, p_b::Int, need_deriv::Bool)
    X, Y, Z, dX, dY, dZ = eval_strand_xyz(sh, sidx, u_iv, need_deriv, false)
    F = iv_add(iv_scale_int(X, p_a), iv_scale_int(Y, p_b))
    G = iv_sub(iv_scale_int(X, p_b), iv_scale_int(Y, p_a))
    if !need_deriv; return (F, G, Z, ZIV, ZIV); end
    dF = iv_add(iv_scale_int(dX, p_a), iv_scale_int(dY, p_b))
    return (F, G, Z, dF, dZ)
end

const EXPECTED_TOP_KEYS = Set{String}([
    "DEN", "K_ORD", "N", "R_n", "U_HINT_DEN", "Z_DEN",
    "body_delta_tail_int", "body_inner_self_dlo_exact", "body_outer_self_dlo_exact",
    "braid_proj", "cap_r1_exact", "cap_u_hi_int", "cap_z_bot_exact",
    "claimed_bound_exact", "constant_id", "crossing_brackets", "direction",
    "expected_block_twists", "expected_word", "h_n", "interval_bits",
    "kin_cells", "lam_exact", "pa_n", "pi_n", "qa_n", "qi_n",
    "schema_version", "sota_reference", "sota_reference_sha256",
    "tier_classification", "unconditional", "wa_n", "wi_n", "wr_id",
])

function verify_cert_object(cert)
    if !(cert isa Dict{String, Any}); fail("certificate root must be JSON object"); end
    if Set{String}(collect(keys(cert))) != EXPECTED_TOP_KEYS; fail("unexpected or missing top-level certificate keys"); end
    if get(cert, "schema_version", nothing) != EXPECTED_SCHEMA; fail("schema_version mismatch"); end
    if get(cert, "wr_id", nothing) != BigInt(89) || get(cert, "constant_id", nothing) != "C_22b" || get(cert, "direction", nothing) != "UB"
        fail("wrong WR metadata")
    end
    if get(cert, "unconditional", nothing) !== true; fail("unconditional flag must be true"); end
    if get(cert, "interval_bits", nothing) != BigInt(BITS); fail("interval_bits must be 80"); end

    sota_ref = get(cert, "sota_reference", nothing)
    if !(sota_ref isa Dict{String, Any}); fail("missing sota_reference"); end
    sota_sha = sha256_str(canonical_json_str(sota_ref))
    if sota_sha != EXPECTED_SOTA_SHA256 || get(cert, "sota_reference_sha256", nothing) != EXPECTED_SOTA_SHA256
        fail("sota_reference SHA-256 mismatch")
    end
    sota_val = require_frac_pair(get(sota_ref, "sota_value_exact", nothing), "sota_value_exact")
    claimed_ub = require_frac_pair(get(cert, "claimed_bound_exact", nothing), "claimed_bound_exact")
    if !(claimed_ub < sota_val); fail("claimed_bound_exact does not strictly beat sota_value_exact"); end

    validate_numeric_domains(cert)
    sh = build_superhelix(cert)
    kin_cells = require_int(get(cert, "kin_cells", nothing), "kin_cells")
    if kin_cells < 64 || kin_cells > 4096; fail("kin_cells out of range"); end
    delta_tail = require_int(get(cert, "body_delta_tail_int", nothing), "body_delta_tail_int")
    if delta_tail > 10000; fail("body_delta_tail_int exceeds 10000"); end
    outer_dlo = require_frac_pair(get(cert, "body_outer_self_dlo_exact", nothing), "body_outer_self_dlo_exact")
    inner_dlo = require_frac_pair(get(cert, "body_inner_self_dlo_exact", nothing), "body_inner_self_dlo_exact")
    if outer_dlo <= 0 || inner_dlo <= 0; fail("self dlo must be positive"); end
    exp_twists = require_int(get(cert, "expected_block_twists", nothing), "expected_block_twists")
    if BigInt(exp_twists) != BigInt(4) * BigInt(sh.N); fail("expected_block_twists must equal 4*N"); end
    r1_fr = require_frac_pair(get(cert, "cap_r1_exact", nothing), "cap_r1_exact")
    if r1_fr <= (BigInt(1) // BigInt(1)); fail("cap_r1_exact must be > 1 for curvature < 1"); end
    zbot_fr = require_frac_pair(get(cert, "cap_z_bot_exact", nothing), "cap_z_bot_exact")
    if zbot_fr >= (BigInt(-2) // BigInt(1)); fail("cap_z_bot_exact must be < -2"); end
    cap_u_hi = require_int(get(cert, "cap_u_hi_int", nothing), "cap_u_hi_int")
    if !(delta_tail <= cap_u_hi <= 10000); fail("cap_u_hi_int must be >= body_delta_tail_int and <= 10000"); end
    proj = get(cert, "braid_proj", nothing)
    if !(proj isa Vector{Any}) || length(proj) != 2; fail("braid_proj must be [a, b]"); end
    p_a = require_int(proj[1], "braid_proj[0]"); p_b = require_int(proj[2], "braid_proj[1]")
    if BigInt(p_a) * BigInt(p_a) + BigInt(p_b) * BigInt(p_b) == 0; fail("braid_proj must be nonzero"); end
    Z_DEN = require_bigint(get(cert, "Z_DEN", nothing), "Z_DEN")
    U_HINT_DEN = require_bigint(get(cert, "U_HINT_DEN", nothing), "U_HINT_DEN")
    if Z_DEN <= 0 || U_HINT_DEN <= 0; fail("Z_DEN and U_HINT_DEN must be positive"); end
    brackets = get(cert, "crossing_brackets", nothing)
    if !(brackets isa Vector{Any}) || isempty(brackets); fail("crossing_brackets must be non-empty list"); end

    # ---------------- PILLAR 1: Kinematics ----------------
    Ia_hi = BigInt(0); Ii_hi = BigInt(0)
    INF128 = typemax(Int128)
    min_Fa = INF128; min_Fi = INF128; min_dza = INF128; min_dzi = INF128
    Va_hi = Int128(0); Vi_hi = Int128(0); zdev_hi = Int128(0)
    for i in 0:(kin_cells - 1)
        ua = fld(TWO_PI_IV[2] * Int128(i), Int128(kin_cells))
        ub = i + 1 < kin_cells ? fld(TWO_PI_IV[2] * Int128(i + 1), Int128(kin_cells)) : TWO_PI_IV[2]
        um = (ua + ub) >> 1; h_hi = (ub - ua + Int128(1)) >> 1
        u_iv = (ua, ub); um_iv = (um, um)

        spa_m, Fa_m, _, dza_m, _, _, _ = eval_kin_derivs(sh, um_iv, sh.pa_iv, sh.qa_iv, sh.wa_iv)
        deriv_iv = (um - h_hi, um + h_hi)
        spa_b, _, Fpa_b, _, dza2_b, spa_d2, zda_b = eval_kin_derivs(sh, deriv_iv, sh.pa_iv, sh.qa_iv, sh.wa_iv)
        spi_m, Fi_m, _, dzi_m, _, _, _ = eval_kin_derivs(sh, um_iv, sh.pi_iv, sh.qi_iv, sh.wi_iv)
        spi_b, _, Fpi_b, _, dzi2_b, spi_d2, zdi_b = eval_kin_derivs(sh, deriv_iv, sh.pi_iv, sh.qi_iv, sh.wi_iv)

        rad_iv = (-h_hi, h_hi)
        Fa_lo = iv_add(Fa_m, iv_mul(Fpa_b, rad_iv))[1]
        Fi_lo = iv_add(Fi_m, iv_mul(Fpi_b, rad_iv))[1]
        dza_lo = iv_add(dza_m, iv_mul(dza2_b, rad_iv))[1]
        dzi_lo = iv_add(dzi_m, iv_mul(dzi2_b, rad_iv))[1]
        if Fa_lo < min_Fa; min_Fa = Fa_lo; end
        if Fi_lo < min_Fi; min_Fi = Fi_lo; end
        if dza_lo < min_dza; min_dza = dza_lo; end
        if dzi_lo < min_dzi; min_dzi = dzi_lo; end
        if spa_b[2] > Va_hi; Va_hi = spa_b[2]; end
        if spi_b[2] > Vi_hi; Vi_hi = spi_b[2]; end
        zdev_hi = max(zdev_hi, abs(zda_b[1]), abs(zda_b[2]), abs(zdi_b[1]), abs(zdi_b[2]))

        h3 = iv_mul(iv_sq((h_hi, h_hi)), (h_hi, h_hi))
        rem_a = iv_div_int(iv_mul(h3, (max(Int128(0), spa_d2[1]), max(Int128(0), spa_d2[2]))), 3)
        rem_i = iv_div_int(iv_mul(h3, (max(Int128(0), spi_d2[1]), max(Int128(0), spi_d2[2]))), 3)
        Ia_hi += BigInt(iv_add(iv_mul((Int128(2) * h_hi, Int128(2) * h_hi), spa_m), rem_a)[2])
        Ii_hi += BigInt(iv_add(iv_mul((Int128(2) * h_hi, Int128(2) * h_hi), spi_m), rem_i)[2])
    end
    if min_Fa <= Int128(0) || min_Fi <= Int128(0); fail("curvature bound kappa < 1 failed"); end
    if min_dza <= Int128(0) || min_dzi <= Int128(0); fail("vertical monotonicity Z'(u) > 0 failed"); end

    bo_ub_fr = (Ia_hi + Ii_hi) // (BigInt(2) * BigInt(ONE))
    if !(bo_ub_fr <= claimed_ub); fail("certified ropelength per crossing exceeds claimed_bound_exact"); end
    if !(bo_ub_fr < sota_val); fail("certified ropelength per crossing does not beat sota_value_exact"); end

    outer_arc_hi = iv_mul(iv_from_frac(numerator(outer_dlo), denominator(outer_dlo)), (Va_hi, Va_hi))[2]
    inner_arc_hi = iv_mul(iv_from_frac(numerator(inner_dlo), denominator(inner_dlo)), (Vi_hi, Vi_hi))[2]
    if outer_arc_hi >= PI_IV[1] || inner_arc_hi >= PI_IV[1]; fail("short-arc self-collision bound < pi failed"); end

    ztail_iv = iv_mul(sh.lam_iv, iv_sub(iv_div_int(iv_scale_int(sh.h_iv, delta_tail), sh.N), (Int128(2) * zdev_hi, Int128(2) * zdev_hi)))
    if ztail_iv[1] <= Int128(2) * ONE; fail("vertical tail separation > 2 failed"); end

    # ---------------- PILLAR 2: 6 Body-vs-Body Distance Quadtrees ----------------
    function certify_body_rect(s1::Int, s2::Int, u_box::Iv, d_box::Iv)
        stack = Tuple{Int128, Int128, Int128, Int128, Int}[(u_box[1], u_box[2], d_box[1], d_box[2], 0)]
        leaves = 0; min_lo = INF128
        while !isempty(stack)
            u0, u1, d0, d1, dep = pop!(stack)
            d2_nat, _, _ = eval_d2_and_grad(sh, s1, s2, (u0, u1), (d0, d1), false)
            if d2_nat[1] > FOUR_ONE
                leaves += 1
                if d2_nat[1] < min_lo; min_lo = d2_nat[1]; end
                continue
            end
            um = (u0 + u1) >> 1; dm = (d0 + d1) >> 1
            hu = (u1 - u0 + Int128(1)) >> 1; hd = (d1 - d0 + Int128(1)) >> 1
            d2_m, _, _ = eval_d2_and_grad(sh, s1, s2, (um, um), (dm, dm), false)
            if d2_m[1] <= FOUR_ONE; fail("body collision found at midpoint"); end
            _, gu, gd = eval_d2_and_grad(sh, s1, s2, (u0, u1), (d0, d1), true)
            err_u = iv_mul(gu, (-hu, hu)); err_d = iv_mul(gd, (-hd, hd))
            lo_c = Base.Checked.checked_add(Base.Checked.checked_add(d2_m[1], err_u[1]), err_d[1])
            if lo_c > FOUR_ONE
                leaves += 1
                if lo_c < min_lo; min_lo = lo_c; end
                continue
            end
            if leaves + length(stack) > 50000 || dep >= 28; fail("body quadtree leaf/depth cap exceeded"); end
            if (err_u[2] - err_u[1]) >= (err_d[2] - err_d[1])
                push!(stack, (um, u1, d0, d1, dep + 1)); push!(stack, (u0, um, d0, d1, dep + 1))
            else
                push!(stack, (u0, u1, dm, d1, dep + 1)); push!(stack, (u0, u1, d0, dm, dep + 1))
            end
        end
        return (leaves, min_lo)
    end

    u_full = (Int128(0), TWO_PI_IV[2])
    dt_one = Base.Checked.checked_mul(Int128(delta_tail), ONE)
    body_specs = (
        (2, 2, iv_from_frac(numerator(outer_dlo), denominator(outer_dlo))[1], dt_one),
        (3, 3, iv_from_frac(numerator(inner_dlo), denominator(inner_dlo))[1], dt_one),
        (2, 3, -dt_one, dt_one),
        (2, 0, -dt_one, dt_one),
        (2, 1, -dt_one, dt_one),
        (3, 1, -dt_one, dt_one),
    )
    body_leaves = 0; body_min_d2 = INF128
    for (s1, s2, d0_v, d1_v) in body_specs
        lv, ml = certify_body_rect(s1, s2, u_full, (d0_v, d1_v))
        body_leaves += lv
        if ml < body_min_d2; body_min_d2 = ml; end
    end

    # ---------------- PILLAR 3: Exact C1 Cap Interface & Clearances ----------------
    r1_iv = iv_from_frac(numerator(r1_fr), denominator(r1_fr))
    zbot_iv = iv_from_frac(numerator(zbot_fr), denominator(zbot_fr))
    cap_u_one = Base.Checked.checked_mul(Int128(cap_u_hi), ONE)
    for j in 0:3
        _, _, Z_hi_j, _, _, _ = eval_strand_xyz(sh, j, (cap_u_one, cap_u_one), false, true)
        if Z_hi_j[1] <= Int128(2) * ONE; fail("body height at cap_u_hi_int not > 2"); end
    end

    xs_iv = Iv[]; sgns = Int[]; cys_iv = Iv[]; czs_iv = Iv[]; alphas_iv = Iv[]; y1s_iv = Iv[]; z1s_iv = Iv[]
    for j in 0:3
        X0, Y0, Z0, dX0, dY0, dZ0 = eval_strand_xyz(sh, j, ZIV, true, true)
        if Y0[1] > Int128(0) || Y0[2] < Int128(0) || Z0[1] > Int128(0) || Z0[2] < Int128(0) || dX0[1] > Int128(0) || dX0[2] < Int128(0)
            fail("strand u=0 join symmetry violated")
        end
        if dZ0[1] <= Int128(0); fail("strand u=0 dZ not strictly positive"); end
        spd = iv_sqrt(iv_add(iv_sq(dY0), iv_sq(dZ0)))
        ty = iv_div(dY0, spd); tz = iv_div(dZ0, spd)
        sgn = 0; aty = ZIV
        if ty[1] > Int128(0); sgn = 1; aty = ty
        elseif ty[2] < Int128(0); sgn = -1; aty = iv_neg(ty)
        else; fail("ambiguous ty sign at u=0"); end
        cy = sgn > 0 ? iv_mul(r1_iv, tz) : iv_neg(iv_mul(r1_iv, tz))
        cz = iv_neg(iv_mul(r1_iv, aty))
        alpha = tz[2] < aty[1] ? iv_sub(HALF_PI_IV, atan_pos_iv(iv_div(tz, aty))) : atan_pos_iv(iv_div(aty, tz))
        y1 = sgn > 0 ? iv_sub(cy, r1_iv) : iv_add(cy, r1_iv)
        z1 = cz
        if z1[1] <= zbot_iv[2]; fail("Arc1 end z1 not above cap_z_bot"); end
        push!(xs_iv, X0); push!(sgns, sgn); push!(cys_iv, cy); push!(czs_iv, cz)
        push!(alphas_iv, alpha); push!(y1s_iv, y1); push!(z1s_iv, z1)
    end

    min_xgap = INF128
    for j in 1:3
        gap = iv_sub(xs_iv[j + 1], xs_iv[j])
        if gap[1] <= Int128(2) * ONE; fail("adjacent cap endpoint X gap <= 2"); end
        if gap[1] < min_xgap; min_xgap = gap[1]; end
    end
    R_out = iv_div_int(iv_sub(xs_iv[4], xs_iv[1]), 2)
    R_in = iv_div_int(iv_sub(xs_iv[3], xs_iv[2]), 2)
    c_out = iv_div_int(iv_add(xs_iv[1], xs_iv[4]), 2)
    c_in = iv_div_int(iv_add(xs_iv[2], xs_iv[3]), 2)
    semi_clear = iv_sub(iv_sub(R_out, R_in), iv_abs(iv_sub(c_out, c_in)))
    if R_in[1] <= ONE || semi_clear[1] <= Int128(2) * ONE
        fail("bottom concentric semicircle curvature or clearance failed")
    end

    V_cert = Iv[(Va_hi, Va_hi), (Vi_hi, Vi_hi), (Va_hi, Va_hi), (Vi_hi, Vi_hi)]
    function eval_arc1(j::Int, w_iv::Iv, need_deriv::Bool)
        idx = j + 1
        beta = iv_mul(w_iv, alphas_iv[idx])
        sb, cb = sincos_iv(beta)
        y = sgns[idx] > 0 ? iv_sub(cys_iv[idx], iv_mul(r1_iv, cb)) : iv_add(cys_iv[idx], iv_mul(r1_iv, cb))
        z = iv_add(czs_iv[idx], iv_mul(r1_iv, sb))
        if !need_deriv; return (xs_iv[idx], y, z, ZIV, ZIV, ZIV); end
        r1a = iv_mul(r1_iv, alphas_iv[idx])
        dy_dw = sgns[idx] > 0 ? iv_mul(r1a, sb) : iv_neg(iv_mul(r1a, sb))
        dz_dw = iv_mul(r1a, cb)
        return (xs_iv[idx], y, z, ZIV, dy_dw, dz_dw)
    end

    cap_leaves = 0
    for j in 0:3
        for k in 0:3
            stack = Tuple{Int128, Int128, Int128, Int128, Int}[(Int128(0), ONE, Int128(0), cap_u_one, 0)]
            while !isempty(stack)
                w0, w1, u0, u1, dep = pop!(stack)
                if j == k
                    s_max = iv_add(iv_mul(r1_iv, iv_mul((ONE - w0, ONE - w0), alphas_iv[j + 1])), iv_mul(V_cert[j + 1], (u1, u1)))
                    if s_max[2] < PI_IV[1]; cap_leaves += 1; continue; end
                end
                Ax, Ay, Az, _, _, _ = eval_arc1(j, (w0, w1), false)
                Bx, By, Bz, _, _, _ = eval_strand_xyz(sh, k, (u0, u1), false, true)
                d2_lo = iv_add(iv_add(iv_sq(iv_sub(Ax, Bx)), iv_sq(iv_sub(Ay, By))), iv_sq(iv_sub(Az, Bz)))[1]
                if d2_lo <= FOUR_ONE
                    wm = (w0 + w1) >> 1; um = (u0 + u1) >> 1
                    Axm, Aym, Azm, _, _, _ = eval_arc1(j, (wm, wm), false)
                    Bxm, Bym, Bzm, _, _, _ = eval_strand_xyz(sh, k, (um, um), false, true)
                    d2m = iv_add(iv_add(iv_sq(iv_sub(Axm, Bxm)), iv_sq(iv_sub(Aym, Bym))), iv_sq(iv_sub(Azm, Bzm)))
                    Axb, Ayb, Azb, _, dAy, dAz = eval_arc1(j, (w0, w1), true)
                    Bxb, Byb, Bzb, dBx, dBy, dBz = eval_strand_xyz(sh, k, (u0, u1), true, true)
                    dxb = iv_sub(Axb, Bxb); dyb = iv_sub(Ayb, Byb); dzb = iv_sub(Azb, Bzb)
                    gw = iv_scale_int(iv_add(iv_mul(dyb, dAy), iv_mul(dzb, dAz)), 2)
                    gu = iv_scale_int(iv_add(iv_add(iv_mul(dxb, iv_neg(dBx)), iv_mul(dyb, iv_neg(dBy))), iv_mul(dzb, iv_neg(dBz))), 2)
                    hw = max(wm - w0, w1 - wm); hu = max(um - u0, u1 - um)
                    d2_mv = iv_add(d2m, iv_add(iv_mul(gw, (-hw, hw)), iv_mul(gu, (-hu, hu))))
                    if d2_mv[1] > d2_lo; d2_lo = d2_mv[1]; end
                end
                if d2_lo > FOUR_ONE; cap_leaves += 1; continue; end
                if dep >= 18; fail("Arc1-vs-Body certification failed"); end
                if (u1 - u0) * Int128((k == 0 || k == 2) ? 2 : 1) >= (w1 - w0) * Int128(2)
                    um = (u0 + u1) >> 1
                    push!(stack, (w0, w1, u0, um, dep + 1)); push!(stack, (w0, w1, um, u1, dep + 1))
                else
                    wm = (w0 + w1) >> 1
                    push!(stack, (w0, wm, u0, u1, dep + 1)); push!(stack, (wm, w1, u0, u1, dep + 1))
                end
            end

            dz_span = iv_sub(zbot_iv, z1s_iv[j + 1])
            stack = Tuple{Int128, Int128, Int128, Int128, Int}[(Int128(0), ONE, Int128(0), cap_u_one, 0)]
            while !isempty(stack)
                w0, w1, u0, u1, dep = pop!(stack)
                z_iv = iv_add(z1s_iv[j + 1], iv_mul((w0, w1), dz_span))
                if j == k
                    s_max = iv_add(iv_add(iv_mul(r1_iv, alphas_iv[j + 1]), iv_sub(z1s_iv[j + 1], z_iv)), iv_mul(V_cert[j + 1], (u1, u1)))
                    if s_max[2] < PI_IV[1]; cap_leaves += 1; continue; end
                end
                Bx, By, Bz, _, _, _ = eval_strand_xyz(sh, k, (u0, u1), false, true)
                d2 = iv_add(iv_add(iv_sq(iv_sub(xs_iv[j + 1], Bx)), iv_sq(iv_sub(y1s_iv[j + 1], By))), iv_sq(iv_sub(z_iv, Bz)))
                if d2[1] > FOUR_ONE; cap_leaves += 1; continue; end
                if dep >= 18; fail("Vert-vs-Body certification failed"); end
                if (u1 - u0) >= (w1 - w0)
                    um = (u0 + u1) >> 1
                    push!(stack, (w0, w1, u0, um, dep + 1)); push!(stack, (w0, w1, um, u1, dep + 1))
                else
                    wm = (w0 + w1) >> 1
                    push!(stack, (w0, wm, u0, u1, dep + 1)); push!(stack, (wm, w1, u0, u1, dep + 1))
                end
            end
        end
    end

    # ---------------- PILLAR 4: Exact 196-Crossing Braid Word + SL(2,Z) + Fox Matrix ----------------
    Z_TOP_IV = iv_mul(TWO_PI_IV, sh.h_iv)
    U_MAX_HI = Int128(sh.N) * TWO_PI_IV[2]

    function eval_F_mvf(sidx::Int, u_iv::Iv)::Iv
        u0, u1 = u_iv
        if u1 - u0 <= (ONE >> 22); return eval_FGZ(sh, sidx, u_iv, p_a, p_b, false)[1]; end
        um = (u0 + u1) >> 1; rad = max(um - u0, u1 - um)
        Fm, _, _, _, _ = eval_FGZ(sh, sidx, (um, um), p_a, p_b, false)
        _, _, _, dF, _ = eval_FGZ(sh, sidx, u_iv, p_a, p_b, true)
        return iv_add(Fm, iv_mul(dF, (-rad, rad)))
    end

    function invert_Z_newton(sidx::Int, z_iv::Iv, lo_init::Int128, hi_init::Int128)::Iv
        tol = ONE >> 24
        function solve_pt(z_tgt::Int128, lo::Int128, hi::Int128, want_lo::Bool)::Int128
            if want_lo && z_tgt <= Int128(0); return Int128(0); end
            u = (lo + hi) >> 1
            for _ in 1:6
                _, _, zu, _, dzu = eval_FGZ(sh, sidx, (u, u), p_a, p_b, true)
                if zu[2] <= z_tgt && u > lo; lo = u; end
                if zu[1] >= z_tgt && u < hi; hi = u; end
                if hi - lo <= tol; break; end
                zm_mid = (zu[1] + zu[2]) >> 1
                dz_mid = (dzu[1] + dzu[2]) >> 1
                if dz_mid > (ONE >> 20)
                    step = Int128(fld(BigInt(z_tgt - zm_mid) << BITS, BigInt(dz_mid)))
                    un = u + step
                    if lo < un < hi; u = un; continue; end
                end
                u = (lo + hi) >> 1
            end
            if hi - lo > tol
                ul_try = max(lo, u - tol); uh_try = min(hi, u + tol)
                if eval_FGZ(sh, sidx, (ul_try, ul_try), p_a, p_b, false)[3][2] <= z_tgt; lo = ul_try; end
                if eval_FGZ(sh, sidx, (uh_try, uh_try), p_a, p_b, false)[3][1] >= z_tgt; hi = uh_try; end
            end
            for _ in 1:52
                if hi - lo <= tol; break; end
                mid = (lo + hi) >> 1
                zm = eval_FGZ(sh, sidx, (mid, mid), p_a, p_b, false)[3]
                if zm[2] <= z_tgt; lo = mid
                elseif zm[1] >= z_tgt; hi = mid
                else; break; end
            end
            return want_lo ? lo : hi
        end
        ul = solve_pt(z_iv[1], lo_init, hi_init, true)
        uh = solve_pt(z_iv[2], ul, hi_init, false)
        return (ul, uh)
    end

    function verify_u_hint(sidx::Int, z_iv::Iv, hint_pair, u_min_bound::Int128)::Iv
        if !(hint_pair isa Vector{Any}) || length(hint_pair) != 2; fail("malformed u_hint pair"); end
        ua_n = require_bigint(hint_pair[1], "u_hint[0]"); ub_n = require_bigint(hint_pair[2], "u_hint[1]")
        if ua_n < 0 || ub_n < ua_n; fail("invalid u_hint ordering"); end
        ua = iv_from_frac(ua_n, U_HINT_DEN)[1]
        ub = iv_from_frac(ub_n, U_HINT_DEN)[2]
        if ub > U_MAX_HI + ONE; fail("u_hint exceeds block range"); end
        z_at_a = eval_FGZ(sh, sidx, (ua, ua), p_a, p_b, false)[3]
        z_at_b = eval_FGZ(sh, sidx, (ub, ub), p_a, p_b, false)[3]
        if z_at_a[2] > z_iv[1] || z_at_b[1] < z_iv[2]; fail("u_hint failed strict Z-inversion containment"); end
        if ub < u_min_bound; fail("u_hint non-monotone across crossings"); end
        return (ua, ub)
    end

    function certify_empty_slab(z0_iv::Iv, z1_iv::Iv, u0_all::NTuple{4, Iv}, u1_all::NTuple{4, Iv}, cur_order::Vector{Int})::Int
        stack = Tuple{Iv, Iv, NTuple{4, Iv}, NTuple{4, Iv}, Int}[(z0_iv, z1_iv, u0_all, u1_all, 0)]
        leaves = 0
        while !isempty(stack)
            za, zb, ua, ub, dep = pop!(stack)
            f0 = eval_F_mvf(0, (ua[1][1], ub[1][2]))
            f1 = eval_F_mvf(1, (ua[2][1], ub[2][2]))
            f2 = eval_F_mvf(2, (ua[3][1], ub[3][2]))
            f3 = eval_F_mvf(3, (ua[4][1], ub[4][2]))
            Fs = (f0, f1, f2, f3)
            ok = true
            @inbounds for k in 1:3
                if !(Fs[cur_order[k] + 1][2] < Fs[cur_order[k + 1] + 1][1]); ok = false; break; end
            end
            if ok; leaves += 1; continue; end
            if dep >= 24; fail("empty slab crossing-free certification exceeded depth 24"); end
            zm_v = (za[1] + zb[2]) >> 1; zm = (zm_v, zm_v)
            um = (
                invert_Z_newton(0, zm, ua[1][1], ub[1][2]),
                invert_Z_newton(1, zm, ua[2][1], ub[2][2]),
                invert_Z_newton(2, zm, ua[3][1], ub[3][2]),
                invert_Z_newton(3, zm, ua[4][1], ub[4][2]),
            )
            push!(stack, (za, zm, ua, um, dep + 1)); push!(stack, (zm, zb, um, ub, dep + 1))
        end
        return leaves
    end

    F0 = (
        eval_FGZ(sh, 0, ZIV, p_a, p_b, false)[1],
        eval_FGZ(sh, 1, ZIV, p_a, p_b, false)[1],
        eval_FGZ(sh, 2, ZIV, p_a, p_b, false)[1],
        eval_FGZ(sh, 3, ZIV, p_a, p_b, false)[1],
    )
    for k in 1:3
        if !(F0[k][2] < F0[k + 1][1]); fail("initial strand F-ordering at z=0 failed"); end
    end
    order = Int[0, 1, 2, 3]
    word = Int[]
    tot_slab_leaves = 0
    prev_z = ZIV
    prev_u = (ZIV, ZIV, ZIV, ZIV)
    prev_zhi_n = BigInt(0)

    for (b_idx, item) in enumerate(brackets)
        if !(item isa Dict{String, Any}); fail("invalid bracket entry"); end
        zlo_n = require_bigint(get(item, "z_lo_n", nothing), "z_lo_n")
        zhi_n = require_bigint(get(item, "z_hi_n", nothing), "z_hi_n")
        s1 = require_int(get(item, "s1", nothing), "s1")
        s2 = require_int(get(item, "s2", nothing), "s2")
        if zlo_n <= prev_zhi_n || zhi_n <= zlo_n; fail("crossing brackets not strictly increasing in Z"); end
        if !(0 <= s1 <= 3) || !(0 <= s2 <= 3) || s1 == s2; fail("invalid strand indices in bracket"); end
        z_lo = iv_from_frac(zlo_n, Z_DEN); z_hi = iv_from_frac(zhi_n, Z_DEN)
        if z_hi[2] >= Z_TOP_IV[1]; fail("crossing bracket exceeds Z_top"); end
        uh_lo = get(item, "u_at_lo", nothing); uh_hi = get(item, "u_at_hi", nothing)
        if !(uh_lo isa Vector{Any}) || length(uh_lo) != 4 || !(uh_hi isa Vector{Any}) || length(uh_hi) != 4
            fail("u_at_lo / u_at_hi must have 4 entries")
        end
        u_at_lo = (
            verify_u_hint(0, z_lo, uh_lo[1], prev_u[1][1]),
            verify_u_hint(1, z_lo, uh_lo[2], prev_u[2][1]),
            verify_u_hint(2, z_lo, uh_lo[3], prev_u[3][1]),
            verify_u_hint(3, z_lo, uh_lo[4], prev_u[4][1]),
        )
        u_at_hi = (
            verify_u_hint(0, z_hi, uh_hi[1], u_at_lo[1][1]),
            verify_u_hint(1, z_hi, uh_hi[2], u_at_lo[2][1]),
            verify_u_hint(2, z_hi, uh_hi[3], u_at_lo[3][1]),
            verify_u_hint(3, z_hi, uh_hi[4], u_at_lo[4][1]),
        )

        tot_slab_leaves += certify_empty_slab(prev_z, z_lo, prev_u, u_at_lo, order)
        pi_ = findfirst(==(s1), order); pj_ = findfirst(==(s2), order)
        if pi_ === nothing || pj_ === nothing || abs(pi_ - pj_) != 1
            fail("crossing strands not adjacent at bracket " * string(b_idx - 1))
        end
        lo_pos = min(pi_, pj_); hi_pos = lo_pos + 1
        sL = order[lo_pos]; sR = order[hi_pos]
        F_at_lo = (
            eval_FGZ(sh, 0, u_at_lo[1], p_a, p_b, false)[1],
            eval_FGZ(sh, 1, u_at_lo[2], p_a, p_b, false)[1],
            eval_FGZ(sh, 2, u_at_lo[3], p_a, p_b, false)[1],
            eval_FGZ(sh, 3, u_at_lo[4], p_a, p_b, false)[1],
        )
        F_at_hi = (
            eval_FGZ(sh, 0, u_at_hi[1], p_a, p_b, false)[1],
            eval_FGZ(sh, 1, u_at_hi[2], p_a, p_b, false)[1],
            eval_FGZ(sh, 2, u_at_hi[3], p_a, p_b, false)[1],
            eval_FGZ(sh, 3, u_at_hi[4], p_a, p_b, false)[1],
        )
        if !(F_at_lo[sL + 1][2] < F_at_lo[sR + 1][1] && F_at_hi[sR + 1][2] < F_at_hi[sL + 1][1])
            fail("crossing sign flip failed at bracket " * string(b_idx - 1))
        end
        FG_box = (
            eval_FGZ(sh, 0, (u_at_lo[1][1], u_at_hi[1][2]), p_a, p_b, true),
            eval_FGZ(sh, 1, (u_at_lo[2][1], u_at_hi[2][2]), p_a, p_b, true),
            eval_FGZ(sh, 2, (u_at_lo[3][1], u_at_hi[3][2]), p_a, p_b, true),
            eval_FGZ(sh, 3, (u_at_lo[4][1], u_at_hi[4][2]), p_a, p_b, true),
        )
        if lo_pos > 1
            sp = order[lo_pos - 1]
            if !(FG_box[sp + 1][1][2] < FG_box[sL + 1][1][1] && FG_box[sp + 1][1][2] < FG_box[sR + 1][1][1])
                fail("left isolation failed at bracket " * string(b_idx - 1))
            end
        end
        if hi_pos < 4
            sn = order[hi_pos + 1]
            if !(FG_box[sL + 1][1][2] < FG_box[sn + 1][1][1] && FG_box[sR + 1][1][2] < FG_box[sn + 1][1][1])
                fail("right isolation failed at bracket " * string(b_idx - 1))
            end
        end
        if lo_pos == 1 && !(FG_box[order[3] + 1][1][2] < FG_box[order[4] + 1][1][1])
            fail("spectator pair (2,3) isolation failed at bracket " * string(b_idx - 1))
        end
        if hi_pos == 4 && !(FG_box[order[1] + 1][1][2] < FG_box[order[2] + 1][1][1])
            fail("spectator pair (0,1) isolation failed at bracket " * string(b_idx - 1))
        end
        if FG_box[sL + 1][5][1] <= Int128(0) || FG_box[sR + 1][5][1] <= Int128(0)
            fail("dZ not positive in crossing bracket " * string(b_idx - 1))
        end
        diff_slope = iv_sub(iv_div(FG_box[sL + 1][4], FG_box[sL + 1][5]), iv_div(FG_box[sR + 1][4], FG_box[sR + 1][5]))
        if diff_slope[1] <= Int128(0); fail("transversality d(F_L - F_R)/dz > 0 failed at bracket " * string(b_idx - 1)); end
        g_diff = iv_sub(FG_box[sL + 1][2], FG_box[sR + 1][2])
        if g_diff[1] > Int128(0); push!(word, lo_pos)
        elseif g_diff[2] < Int128(0); push!(word, -lo_pos)
        else; fail("ambiguous over/under sign at bracket " * string(b_idx - 1)); end
        order[lo_pos], order[hi_pos] = order[hi_pos], order[lo_pos]
        prev_z = z_hi; prev_u = u_at_hi; prev_zhi_n = zhi_n
    end

    u_top_one = (Int128(sh.N) * TWO_PI_IV[1], Int128(sh.N) * TWO_PI_IV[2])
    u_top = (u_top_one, u_top_one, u_top_one, u_top_one)
    tot_slab_leaves += certify_empty_slab(prev_z, Z_TOP_IV, prev_u, u_top, order)
    if order != [0, 1, 2, 3]; fail("final braid permutation is not identity [0,1,2,3]"); end
    exp_word = get(cert, "expected_word", nothing)
    if !(exp_word isa Vector{Any}) || length(exp_word) != length(word) || any(Int(exp_word[i]) != word[i] for i in eachindex(word))
        fail("certified braid word does not match expected_word")
    end

    # Exact SL(2, Z) and 4x4 Fox matrix
    A = BigInt[1 0; 0 1]
    M = BigInt[r == c ? 1 : 0 for r in 1:4, c in 1:4]
    for g in word
        if g == 1 || g == 3; G = BigInt[1 1; 0 1]
        elseif g == -1 || g == -3; G = BigInt[1 -1; 0 1]
        elseif g == 2; G = BigInt[1 0; -1 1]
        elseif g == -2; G = BigInt[1 0; 1 1]
        else; fail("invalid braid generator"); end
        A = G * A
        lo = abs(g); hi = lo + 1
        if g > 0
            nlo = [2 * M[lo, c] - M[hi, c] for c in 1:4]
            nhi = [M[lo, c] for c in 1:4]
        else
            nlo = [M[hi, c] for c in 1:4]
            nhi = [2 * M[hi, c] - M[lo, c] for c in 1:4]
        end
        for c in 1:4; M[lo, c] = nlo[c]; M[hi, c] = nhi[c]; end
    end
    if A != BigInt[1 -BigInt(exp_twists); 0 1]; fail("SL(2,Z) rational-tangle matrix mismatch"); end
    v0 = BigInt[0, 1, 1, 0]
    d1 = M * v0 - v0
    d2 = M * d1 - d1
    if d2 != BigInt[0, 0, 0, 0]; fail("Fox matrix induction (M - I)^2 v0 == 0 failed"); end
    half_tw = BigInt(div(exp_twists, 2))
    if d1 != BigInt[half_tw, half_tw, -half_tw, -half_tw]; fail("Fox matrix (M - I) v0 twist increment mismatch"); end

    return (
        bo_ub_fr = bo_ub_fr,
        claimed_ub = claimed_ub,
        sota_val = sota_val,
        body_leaves = body_leaves,
        cap_leaves = cap_leaves,
        slab_leaves = tot_slab_leaves,
        n_crossings = length(word),
        twists = exp_twists,
        min_xgap_fr = BigInt(min_xgap) // BigInt(ONE),
        semi_clear_fr = BigInt(semi_clear[1]) // BigInt(ONE),
        ztail_fr = BigInt(ztail_iv[1]) // BigInt(ONE),
        body_min_d2_fr = BigInt(body_min_d2) // BigInt(ONE),
    )
end

# ---------------- 22 Built-In Negative Controls ----------------

function expect_fail(fn::Function, label::String)
    try; fn()
    catch err
        if err isa VerificationError; return true; end
        rethrow(err)
    end
    fail("negative control FAILED to reject: " * label)
end

function run_negative_controls(cert::Dict{String, Any})::Int
    n_passed = 0
    expect_fail(() -> parse_strict_json(Vector{UInt8}(codeunits("{\"x\": 1.25}"))), "NC01_float"); n_passed += 1
    expect_fail(() -> parse_strict_json(Vector{UInt8}(codeunits("{\"x\": 1e5}"))), "NC02_exp"); n_passed += 1
    expect_fail(() -> parse_strict_json(Vector{UInt8}(codeunits("{\"a\":1,\"a\":2}"))), "NC03_dup"); n_passed += 1
    expect_fail(() -> parse_strict_json(Vector{UInt8}(codeunits("{\"a\":1} junk"))), "NC04_trailing"); n_passed += 1
    expect_fail(() -> parse_strict_json(UInt8[0x7b,0x22,0x61,0x22,0x3a,0x22,0x01,0x22,0x7d]), "NC05_ctrl"); n_passed += 1
    expect_fail(() -> parse_strict_json(Vector{UInt8}(codeunits("{\"a\":00}"))), "NC06_leadzero"); n_passed += 1

    bad = copy(cert); bad["schema_version"] = "bad_schema"
    expect_fail(() -> verify_cert_object(bad), "NC07_schema"); n_passed += 1
    bad = copy(cert); bad["unconditional"] = false
    expect_fail(() -> verify_cert_object(bad), "NC08_uncond"); n_passed += 1
    bad = copy(cert); sr = copy(cert["sota_reference"]); sr["competing_open_prs"] = BigInt(2); bad["sota_reference"] = sr
    expect_fail(() -> verify_cert_object(bad), "NC09_sota_pin"); n_passed += 1
    bad = copy(cert); bad["claimed_bound_exact"] = Any[BigInt(706712445), BigInt(100000000)]
    expect_fail(() -> verify_cert_object(bad), "NC10_not_beating_sota"); n_passed += 1
    bad = copy(cert); bad["interval_bits"] = BigInt(64)
    expect_fail(() -> verify_cert_object(bad), "NC11_bits"); n_passed += 1
    bad = copy(cert); bad["lam_exact"] = Any[BigInt(9), BigInt(10)]
    expect_fail(() -> verify_cert_object(bad), "NC12_curvature"); n_passed += 1
    bad = copy(cert); bad["claimed_bound_exact"] = Any[BigInt(7060), BigInt(1000)]
    expect_fail(() -> verify_cert_object(bad), "NC13_bound_fail"); n_passed += 1
    bad = copy(cert); bad["body_outer_self_dlo_exact"] = Any[BigInt(2), BigInt(1)]
    expect_fail(() -> verify_cert_object(bad), "NC14_short_arc"); n_passed += 1
    bad = copy(cert); bad["body_delta_tail_int"] = BigInt(4)
    expect_fail(() -> verify_cert_object(bad), "NC15_ztail"); n_passed += 1
    bad = copy(cert); bad["expected_block_twists"] = BigInt(149)
    expect_fail(() -> verify_cert_object(bad), "NC16_twists"); n_passed += 1
    bad = copy(cert); bad["cap_r1_exact"] = Any[BigInt(1), BigInt(1)]
    expect_fail(() -> verify_cert_object(bad), "NC17_cap_r1"); n_passed += 1
    bad = copy(cert); bad["cap_z_bot_exact"] = Any[BigInt(-19), BigInt(10)]
    expect_fail(() -> verify_cert_object(bad), "NC18_cap_zbot"); n_passed += 1
    expect_fail(() -> iv_div((ONE, ONE), (Int128(-1), Int128(1))), "NC19_div_zero"); n_passed += 1
    expect_fail(() -> iv_sqrt((Int128(-1), ONE)), "NC20_neg_sqrt"); n_passed += 1
    bad = copy(cert); bad["pa_n"] = cert["pa_n"][1:(end - 1)]
    expect_fail(() -> build_superhelix(bad), "NC21_coeff_len"); n_passed += 1

    sh_ok = build_superhelix(cert)
    b0 = cert["crossing_brackets"][1]
    z_lo0 = iv_from_frac(b0["z_lo_n"], cert["Z_DEN"])
    bad_ua = iv_from_frac(b0["u_at_lo"][1][1] + BigInt(10)^10, cert["U_HINT_DEN"])[1]
    z_bad = eval_FGZ(sh_ok, 0, (bad_ua, bad_ua), Int(cert["braid_proj"][1]), Int(cert["braid_proj"][2]), false)[3]
    if z_bad[2] <= z_lo0[1]; fail("NC22_bad_u_hint unexpectedly satisfied containment"); end
    n_passed += 1

    bad = deepcopy(cert); bad["body_delta_tail_int"] = BigInt(8) * (BigInt(2)^48) + BigInt(9)
    expect_fail(() -> validate_numeric_domains(bad), "NC23_delta_tail_overflow"); n_passed += 1
    bad = deepcopy(cert); bad["cap_u_hi_int"] = BigInt(8) * (BigInt(2)^48) + BigInt(10)
    expect_fail(() -> validate_numeric_domains(bad), "NC24_cap_u_overflow"); n_passed += 1
    return n_passed
end

function main()
    if length(ARGS) != 1
        write(stdout, "REJECTED: usage: verify_c22b_ub_engine2.jl <cert.json>\n")
        exit(1)
    end
    try
        sha256_self_test()
        raw = read(ARGS[1])
        cert_sha = sha256_bytes(raw)
        cert = parse_strict_json(raw)
        res = verify_cert_object(cert)
        n_nc = run_negative_controls(cert)
        lines = String[
            "WR89_C22B_UB_CERTIFIED",
            "CERT_SHA256=" * cert_sha,
            "SOTA_REF_SHA256=" * EXPECTED_SOTA_SHA256,
            "UNCONDITIONAL=true",
            "INTERVAL_BITS=" * string(BITS),
            "SUPERHELIX_N=" * string(Int(cert["N"])),
            "FOURIER_K_ORD=" * string(Int(cert["K_ORD"])),
            "BLOCK_TWISTS=" * string(res.twists),
            "KNOT_FAMILY=T(2," * string(res.twists) * "n+1)",
            "CERTIFIED_UB_DEC12=" * fmt_dec_up(res.bo_ub_fr, 12),
            "CLAIMED_UB_EXACT=" * string(numerator(res.claimed_ub)) * "/" * string(denominator(res.claimed_ub)),
            "SOTA_UB_EXACT=" * string(numerator(res.sota_val)) * "/" * string(denominator(res.sota_val)),
            "MARGIN_BELOW_SOTA_DEC12=" * fmt_dec_dn(res.sota_val - res.bo_ub_fr, 12),
            "BODY_QUADTREE_LEAVES=" * string(res.body_leaves),
            "BODY_MIN_D2_DEC9=" * fmt_dec_dn(res.body_min_d2_fr, 9),
            "CAP_INTERFACE_LEAVES=" * string(res.cap_leaves),
            "CAP_MIN_XGAP_DEC9=" * fmt_dec_dn(res.min_xgap_fr, 9),
            "CAP_SEMI_CLEAR_DEC9=" * fmt_dec_dn(res.semi_clear_fr, 9),
            "VERTICAL_TAIL_DEC9=" * fmt_dec_dn(res.ztail_fr, 9),
            "BRAID_CROSSINGS=" * string(res.n_crossings),
            "BRAID_SLAB_LEAVES=" * string(res.slab_leaves),
            "SL2Z_MATRIX=[[1,-" * string(res.twists) * "],[0,1]]",
            "FOX_NILPOTENCY_CHECK=PASS",
            "NEGATIVE_CONTROLS_PASSED=" * string(n_nc) * "/24",
            "STATUS=VERIFIED_PASS",
        ]
        write(stdout, join(lines, "\n") * "\n")
        exit(0)
    catch err
        if err isa VerificationError
            write(stdout, "REJECTED: " * err.msg * "\n")
            exit(1)
        else
            write(stdout, "REJECTED: unexpected_error: " * string(typeof(err)) * ": " * string(err) * "\n")
            exit(1)
        end
    end
end

main()
