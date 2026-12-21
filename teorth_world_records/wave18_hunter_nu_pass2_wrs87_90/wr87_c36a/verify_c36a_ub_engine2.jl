# Pure Base Julia 1.12.7 Engine 2 Independent Verifier for WR #87 (C_36a UB — Sphere Packing in R^4)
# Zero using/import, zero @assert, zero floats, NIST FIPS 180-4 SHA-256 (20/20 self-tests),
# strict RFC-8259 zero-float JSON parser, strict top-level key whitelist, canonical SOTA SHA-256 pin,
# exact Q LDL^T strict PD, exact Z Sturm sequences, zero-allocation 80-bit Int128 + 256-bit
# 1D centered B&B (Layer 3) & 3D Degree-3 Taylor Model (TM3) B&B (Layers 4 & 5),
# 22 built-in negative controls, 100% bit-identical stdout to Engine 1.

const EXPECTED_SCHEMA = "wr87_c36a_ub_v1"
const EXPECTED_SOTA_SHA256 = "65b432836e91660d65a978d4101678b33164c9de551158c6a7422699f9220357"
const BITS = 80
const ONE = Int128(1) << BITS
const MASK = ONE - Int128(1)
const UMASK = UInt128(MASK)
const M64 = UInt128(0xffffffffffffffff)

const Iv = Tuple{Int128, Int128}
const ZIV = (Int128(0), Int128(0))
const RB = Rational{BigInt}

const EXPECTED_TOP_KEYS = Set{String}([
    "A_blocks_num", "D2", "L", "R_ratio_exact", "R_s_exact", "beta_exact",
    "c_laguerre_num", "claimed_bound_exact", "coeff_den_bits", "constant_id",
    "dimension", "direction", "interval_bits", "m_radial", "r_s_exact",
    "rho0_exact", "rho1_exact", "schema_version", "sota_reference",
    "sota_reference_sha256", "tier_classification", "unconditional", "wr_id",
])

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
            if pos <= n && (0x30 <= raw[pos] <= 0x39); fail("leading zero in integer"); end
        elseif 0x31 <= raw[pos] <= 0x39
            while pos <= n && (0x30 <= raw[pos] <= 0x39); pos += 1; end
        else
            fail("invalid number")
        end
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
        if b == 0x22; return parse_str(); end
        if b == 0x7b
            pos += 1; skip_ws()
            obj = Dict{String, Any}()
            if pos <= n && raw[pos] == 0x7d; pos += 1; return obj; end
            while true
                skip_ws()
                k = parse_str()
                if haskey(obj, k); fail("duplicate JSON key: " * k); end
                skip_ws()
                if pos > n || raw[pos] != 0x3a; fail("expected colon"); end
                pos += 1
                obj[k] = parse_val(depth + 1)
                skip_ws()
                if pos > n; fail("unterminated object"); end
                if raw[pos] == 0x7d; pos += 1; return obj; end
                if raw[pos] != 0x2c; fail("expected comma in object"); end
                pos += 1
            end
        end
        if b == 0x5b
            pos += 1; skip_ws()
            arr = Any[]
            if pos <= n && raw[pos] == 0x5d; pos += 1; return arr; end
            while true
                push!(arr, parse_val(depth + 1))
                skip_ws()
                if pos > n; fail("unterminated array"); end
                if raw[pos] == 0x5d; pos += 1; return arr; end
                if raw[pos] != 0x2c; fail("expected comma in array"); end
                pos += 1
            end
        end
        if b == 0x74
            if pos + 3 > n || raw[pos:(pos + 3)] != UInt8[0x74, 0x72, 0x75, 0x65]; fail("invalid literal"); end
            pos += 4; return true
        end
        if b == 0x66
            if pos + 4 > n || raw[pos:(pos + 4)] != UInt8[0x66, 0x61, 0x6c, 0x73, 0x65]; fail("invalid literal"); end
            pos += 5; return false
        end
        if b == 0x6e
            if pos + 3 > n || raw[pos:(pos + 3)] != UInt8[0x6e, 0x75, 0x6c, 0x6c]; fail("invalid literal"); end
            pos += 4; return nothing
        end
        if b == 0x2d || (0x30 <= b <= 0x39); return parse_int(); end
        fail("unexpected character in JSON")
    end
    val = parse_val(0)
    skip_ws()
    if pos <= n; fail("trailing characters after JSON root"); end
    return val
end

function canonical_json_str(v)::String
    if v === nothing; return "null"; end
    if v isa Bool; return v ? "true" : "false"; end
    if v isa Integer; return string(v); end
    if v isa String
        io = IOBuffer(); write(io, '"')
        for ch in v
            oc = UInt32(ch)
            if ch == '"'; write(io, "\\\"")
            elseif ch == '\\'; write(io, "\\\\")
            elseif oc < 0x20; write(io, "\\u" * lpad(string(oc, base=16), 4, '0'))
            else; write(io, ch); end
        end
        write(io, '"'); return String(take!(io))
    end
    if v isa Vector{Any}
        return "[" * join([canonical_json_str(x) for x in v], ",") * "]"
    end
    if v isa Dict{String, Any}
        ks = sort(collect(keys(v)))
        return "{" * join([canonical_json_str(k) * ":" * canonical_json_str(v[k]) for k in ks], ",") * "}"
    end
    fail("unsupported canonical JSON type")
end

function require_bigint(v, name::String)::BigInt
    if v isa Bool || !(v isa Integer); fail(name * " must be integer"); end
    return BigInt(v)
end

require_int(v, name::String)::Int = Int(require_bigint(v, name))

function require_frac_pair(v, name::String)::RB
    if !(v isa Vector{Any}) || length(v) != 2; fail(name * " must be [num, den]"); end
    num = require_bigint(v[1], name * "[0]")
    den = require_bigint(v[2], name * "[1]")
    if den <= 0; fail(name * " denominator must be positive"); end
    return num // den
end

# ---------------- Exact 256-Bit Signed Arithmetic & 80-Bit Intervals ----------------

@inline function umul256(a::UInt128, b::UInt128)::Tuple{UInt128, UInt128}
    a0 = a & M64; a1 = a >> 64
    b0 = b & M64; b1 = b >> 64
    p00 = a0 * b0; p01 = a0 * b1; p10 = a1 * b0; p11 = a1 * b1
    mid1 = (p00 >> 64) + (p01 & M64) + (p10 & M64)
    lo = (p00 & M64) | (mid1 << 64)
    hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid1 >> 64)
    return (hi, lo)
end

@inline function smul256(a::Int128, b::Int128)::Tuple{Int128, UInt128}
    neg = (a < 0) ⊻ (b < 0)
    ua = a < 0 ? unsigned(-a) : unsigned(a)
    ub = b < 0 ? unsigned(-b) : unsigned(b)
    uh, ul = umul256(ua, ub)
    if neg && (uh != 0 || ul != 0)
        nl = ~ul + UInt128(1)
        nh = ~reinterpret(Int128, uh) + (nl == UInt128(0) ? Int128(1) : Int128(0))
        return (nh, nl)
    end
    return (reinterpret(Int128, uh), ul)
end

@inline function sadd256(a::Tuple{Int128, UInt128}, b::Tuple{Int128, UInt128})::Tuple{Int128, UInt128}
    sl = a[2] + b[2]
    c = sl < a[2] ? Int128(1) : Int128(0)
    hi = Base.Checked.checked_add(Base.Checked.checked_add(a[1], b[1]), c)
    return (hi, sl)
end

@inline slt256(a::Tuple{Int128, UInt128}, b::Tuple{Int128, UInt128})::Bool = (a[1] < b[1]) || (a[1] == b[1] && a[2] < b[2])
@inline function sfloor_shr80(x::Tuple{Int128, UInt128})::Int128
    hi_min = -(Int128(1) << 79)
    hi_max = (Int128(1) << 79) - Int128(1)
    if x[1] < hi_min || x[1] > hi_max; fail("sfloor_shr80 result exceeds Int128 range"); end
    return reinterpret(Int128, (reinterpret(UInt128, x[1]) << 48) | (x[2] >> 80))
end
@inline function sceil_shr80(x::Tuple{Int128, UInt128})::Int128
    q = sfloor_shr80(x)
    return (x[2] & UMASK) == UInt128(0) ? q : Base.Checked.checked_add(q, Int128(1))
end

@inline function mul_up(a_pos::Int128, b_pos::Int128)::Int128
    if a_pos < 0 || b_pos < 0; fail("mul_up requires non-negative operands"); end
    uh, ul = umul256(UInt128(a_pos), UInt128(b_pos))
    if uh >= (UInt128(1) << 80); fail("mul_up magnitude exceeds Int128 fixed-point range"); end
    q_u = (uh << 48) | (ul >> 80)
    if q_u > UInt128(typemax(Int128)); fail("mul_up result exceeds Int128"); end
    q = Int128(q_u)
    return (ul & UMASK) == UInt128(0) ? q : Base.Checked.checked_add(q, Int128(1))
end

@inline function mul_dn(a_pos::Int128, b_pos::Int128)::Int128
    if a_pos < 0 || b_pos < 0; fail("mul_dn requires non-negative operands"); end
    uh, ul = umul256(UInt128(a_pos), UInt128(b_pos))
    if uh >= (UInt128(1) << 80); fail("mul_dn magnitude exceeds Int128 fixed-point range"); end
    q_u = (uh << 48) | (ul >> 80)
    if q_u > UInt128(typemax(Int128)); fail("mul_dn result exceeds Int128"); end
    return Int128(q_u)
end

@inline function cdiv128(a::Int128, b::Int128)::Int128
    if a == typemin(Int128); fail("Int128 overflow in cdiv128"); end
    return -fld(-a, b)
end
@inline iv_add(a::Iv, b::Iv)::Iv = (Base.Checked.checked_add(a[1], b[1]), Base.Checked.checked_add(a[2], b[2]))
@inline iv_sub(a::Iv, b::Iv)::Iv = (Base.Checked.checked_sub(a[1], b[2]), Base.Checked.checked_sub(a[2], b[1]))
@inline function iv_neg(a::Iv)::Iv
    if a[1] == typemin(Int128) || a[2] == typemin(Int128); fail("Int128 overflow in iv_neg"); end
    return (-a[2], -a[1])
end
@inline function iv_abs_max(a::Iv)::Int128
    if a[1] == typemin(Int128); fail("Int128 overflow in iv_abs_max"); end
    return (-a[1]) > a[2] ? (-a[1]) : a[2]
end

@inline function iv_scale_int(a::Iv, k::Int)::Iv
    kk = Int128(k)
    return kk >= 0 ? (Base.Checked.checked_mul(a[1], kk), Base.Checked.checked_mul(a[2], kk)) : (Base.Checked.checked_mul(a[2], kk), Base.Checked.checked_mul(a[1], kk))
end

@inline function checked_i128(x::BigInt, label::String)::Int128
    if x < BigInt(typemin(Int128)) || x > BigInt(typemax(Int128)); fail(label * " exceeds Int128 range"); end
    return Int128(x)
end

function checked_A_abs_sum(A::Matrix{Int128})::Int128
    total = BigInt(0)
    for x in A; total += abs(BigInt(x)); end
    return checked_i128(total, "A_abs_sum")
end

@inline function iv_div_int(a::Iv, k::Int)::Iv
    kk = Int128(k)
    return (fld(a[1], kk), cdiv128(a[2], kk))
end

@inline function iv_mul(a::Iv, b::Iv)::Iv
    p1 = smul256(a[1], b[1]); p2 = smul256(a[1], b[2])
    p3 = smul256(a[2], b[1]); p4 = smul256(a[2], b[2])
    mn = slt256(p1, p2) ? p1 : p2
    if slt256(p3, mn); mn = p3; end; if slt256(p4, mn); mn = p4; end
    mx = slt256(p2, p1) ? p1 : p2
    if slt256(mx, p3); mx = p3; end; if slt256(mx, p4); mx = p4; end
    return (sfloor_shr80(mn), sceil_shr80(mx))
end

@inline function iv_sq(a::Iv)::Iv
    a0 = a[1]; a1 = a[2]
    if a0 >= 0; return (mul_dn(a0, a0), mul_up(a1, a1))
    elseif a1 <= 0; return (mul_dn(-a1, -a1), mul_up(-a0, -a0))
    else; m = (-a0) > a1 ? (-a0) : a1; return (Int128(0), mul_up(m, m)); end
end

function iv_from_frac(f::RB)::Iv
    num = numerator(f) << BITS; den = denominator(f)
    return (checked_i128(fld(num, den), "iv_from_frac_lo"), checked_i128(-fld(-num, den), "iv_from_frac_hi"))
end

function iv_div(a::Iv, b::Iv)::Iv
    if b[1] <= 0 && b[2] >= 0; fail("iv_div across zero"); end
    if b[1] < 0; return iv_div(iv_neg(a), iv_neg(b)); end
    n0 = BigInt(a[1]) << BITS; n1 = BigInt(a[2]) << BITS
    b0 = BigInt(b[1]); b1 = BigInt(b[2])
    lo = min(fld(n0, b0), fld(n0, b1), fld(n1, b0), fld(n1, b1))
    hi = max(-fld(-n0, b0), -fld(-n0, b1), -fld(-n1, b0), -fld(-n1, b1))
    return (Int128(lo), Int128(hi))
end

function iv_sqrt(a::Iv)::Iv
    if a[1] < 0; fail("iv_sqrt negative interval"); end
    x0 = BigInt(a[1]) << BITS; x1 = BigInt(a[2]) << BITS
    lo = isqrt(x0); hi = isqrt(x1)
    if hi * hi < x1; hi += BigInt(1); end
    return (Int128(lo), Int128(hi))
end

function iv_exp_pt(v::Int128)::Iv
    lim = Int128(16) << BITS
    if v < -lim || v > lim; fail("iv_exp argument out of certified range"); end
    u_lo = v >> 5; u_hi = (v + Int128(31)) >> 5
    u_iv = (u_lo, u_hi)
    s = (ONE, ONE); term = (ONE, ONE)
    for j in 1:24
        term = iv_mul(term, u_iv)
        term = (fld(term[1], Int128(j)), cdiv128(term[2], Int128(j)))
        s = iv_add(s, term)
    end
    s = (s[1] - Int128(2), s[2] + Int128(2))
    for _ in 1:5; s = iv_sq(s); end
    return s
end

@inline iv_exp(x::Iv)::Iv = (iv_exp_pt(x[1])[1], iv_exp_pt(x[2])[2])

# ---------------- Layer 1: Exact Q LDL^T Strict Positive Definiteness ----------------

function exact_ldlt_pd(A::Matrix{RB})::RB
    n = size(A, 1)
    for i in 1:n, j in (i + 1):n
        if A[i, j] != A[j, i]; fail("matrix block not symmetric"); end
    end
    L = fill(BigInt(0) // BigInt(1), n, n)
    D = fill(BigInt(0) // BigInt(1), n)
    for i in 1:n
        s = A[i, i]
        for k in 1:(i - 1); s -= L[i, k] * L[i, k] * D[k]; end
        if s <= 0; fail("LDL^T non-positive pivot"); end
        D[i] = s; L[i, i] = BigInt(1) // BigInt(1)
        for j in (i + 1):n
            sj = A[j, i]
            for k in 1:(i - 1); sj -= L[j, k] * L[i, k] * D[k]; end
            L[j, i] = sj / s
        end
    end
    return minimum(D)
end

# ---------------- Layer 2: Exact Integer Sturm Sequences ----------------

function laguerre_monomials(D2::Int)::Vector{Vector{RB}}
    z0 = BigInt(0) // BigInt(1); z1 = BigInt(1) // BigInt(1)
    polys = Vector{Vector{RB}}([RB[z1], RB[z1, BigInt(-1) // BigInt(2)]])
    for k in 1:(D2 - 1)
        pc = polys[k + 1]; pp = polys[k]
        nxt = fill(z0, k + 2)
        c1 = BigInt(2 * k + 2) // BigInt(k + 2); c2 = BigInt(1) // BigInt(k + 2); c3 = BigInt(k) // BigInt(k + 2)
        for j in 1:length(pc); nxt[j] += pc[j] * c1; nxt[j + 1] -= pc[j] * c2; end
        for j in 1:length(pp); nxt[j] -= pp[j] * c3; end
        push!(polys, nxt)
    end
    return polys
end

function laguerre_cheb_on_interval(D2::Int, u_mid::RB, u_half::RB)::Vector{Vector{RB}}
    z0 = BigInt(0) // BigInt(1); z1 = BigInt(1) // BigInt(1); h2 = BigInt(1) // BigInt(2)
    function mul_t(p::Vector{RB})::Vector{RB}
        out = fill(z0, length(p) + 1)
        for j in 1:length(p)
            v = p[j]
            if v == 0; continue; end
            if j == 1; out[2] += v
            else; hv = v * h2; out[j - 1] += hv; out[j + 1] += hv; end
        end
        return out
    end
    polys = Vector{Vector{RB}}([RB[z1], RB[z1 - h2 * u_mid, -h2 * u_half]])
    for k in 1:(D2 - 1)
        pc = polys[k + 1]; pp = polys[k]; tp = mul_t(pc)
        nxt = fill(z0, k + 2)
        c_const = (BigInt(2 * k + 2) // BigInt(1)) - u_mid
        inv_k2 = BigInt(1) // BigInt(k + 2); c_prv = BigInt(k) // BigInt(k + 2)
        for j in 1:length(pc); nxt[j] += pc[j] * c_const * inv_k2; end
        for j in 1:length(tp); nxt[j] -= tp[j] * u_half * inv_k2; end
        for j in 1:length(pp); nxt[j] -= pp[j] * c_prv; end
        push!(polys, nxt)
    end
    return polys
end

function poly_to_prim_int(coeffs::Vector{RB})::Vector{BigInt}
    l = BigInt(1)
    for c in coeffs; l = lcm(l, denominator(c)); end
    ints = BigInt[numerator(c) * div(l, denominator(c)) for c in coeffs]
    while length(ints) > 1 && ints[end] == 0; pop!(ints); end
    g = BigInt(0)
    for v in ints; g = gcd(g, abs(v)); end
    if g > 1; for i in eachindex(ints); ints[i] = div(ints[i], g); end; end
    return ints
end

function poly_deriv_int(p::Vector{BigInt})::Vector{BigInt}
    if length(p) <= 1; return BigInt[BigInt(0)]; end
    d = BigInt[BigInt(i - 1) * p[i] for i in 2:length(p)]
    g = BigInt(0); for v in d; g = gcd(g, abs(v)); end
    if g > 1; for i in eachindex(d); d[i] = div(d[i], g); end; end
    return d
end

function poly_neg_prem_sign_preserving(f::Vector{BigInt}, g::Vector{BigInt})::Vector{BigInt}
    r = copy(f); dg = length(g) - 1; lc_g = g[end]; abs_lc = abs(lc_g)
    sgn_g = lc_g > 0 ? BigInt(1) : BigInt(-1)
    while (length(r) - 1) >= dg && !(length(r) == 1 && r[1] == 0)
        dr = length(r) - 1; shift = dr - dg; lc_r = r[end]
        if lc_r != 0
            mul_g = lc_r * sgn_g
            for i in 1:dr; r[i] *= abs_lc; end
            for i in 1:dg; r[shift + i] -= mul_g * g[i]; end
        end
        pop!(r)
        while length(r) > 1 && r[end] == 0; pop!(r); end
    end
    if length(r) == 1 && r[1] == 0; return BigInt[BigInt(0)]; end
    for i in eachindex(r); r[i] = -r[i]; end
    gc = BigInt(0); for v in r; gc = gcd(gc, abs(v)); end
    if gc > 1; for i in eachindex(r); r[i] = div(r[i], gc); end; end
    return r
end

function sturm_roots_on_pos_ray(p_int::Vector{BigInt})::Tuple{Int, Int}
    if p_int[1] == 0; fail("Sturm polynomial vanishes at left endpoint"); end
    seq = Vector{Vector{BigInt}}([p_int, poly_deriv_int(p_int)])
    while length(seq[end]) > 1
        nxt = poly_neg_prem_sign_preserving(seq[end - 1], seq[end])
        if length(nxt) == 1 && nxt[1] == 0; fail("Sturm polynomial is not squarefree"); end
        push!(seq, nxt)
    end
    function sv(vals::Vector{BigInt})::Int
        prev = 0; cnt = 0
        for v in vals
            if v == 0; continue; end
            s = v > 0 ? 1 : -1
            if prev != 0 && prev * s < 0; cnt += 1; end
            prev = s
        end
        return cnt
    end
    return (sv(BigInt[q[1] for q in seq]) - sv(BigInt[q[end] for q in seq]), length(seq))
end

function poly_shift_rational(p_int::Vector{BigInt}, num::BigInt, den::BigInt)::Vector{BigInt}
    d = length(p_int) - 1; out = fill(BigInt(0), d + 1); pw = BigInt[BigInt(1)]; den_pow = den ^ d
    for k in 0:d
        coef = p_int[k + 1] * den_pow
        for j in 1:length(pw); out[j] += coef * pw[j]; end
        if k < d
            den_pow = div(den_pow, den)
            npw = fill(BigInt(0), length(pw) + 1)
            for j in 1:length(pw); npw[j] += pw[j] * num; npw[j + 1] += pw[j]; end
            pw = npw
        end
    end
    gc = BigInt(0); for v in out; gc = gcd(gc, abs(v)); end
    if gc > 1; for i in eachindex(out); out[i] = div(out[i], gc); end; end
    return out
end

# ---------------- Layer 3: 1D Pair Inequality ----------------

function cheb_T_d01!(T0::Vector{Iv}, T1::Vector{Iv}, t_iv::Iv, m::Int, need_d1::Bool)
    @inbounds begin
        T0[1] = (ONE, ONE)
        if need_d1; T1[1] = ZIV; end
        if m >= 2
            T0[2] = t_iv
            if need_d1; T1[2] = (ONE, ONE); end
        end
        two_t = iv_scale_int(t_iv, 2)
        in_unit = (t_iv[1] >= -ONE && t_iv[2] <= ONE)
        for k in 2:(m - 1)
            v0 = iv_sub(iv_mul(two_t, T0[k]), T0[k - 1])
            if in_unit
                v0 = (v0[1] < -ONE ? -ONE : v0[1], v0[2] > ONE ? ONE : v0[2])
            end
            T0[k + 1] = v0
            if need_d1
                v1 = iv_sub(iv_add(iv_scale_int(T0[k], 2), iv_mul(two_t, T1[k])), T1[k - 1])
                if in_unit
                    lim = Int128(k) * Int128(k) * ONE
                    v1 = (v1[1] < -lim ? -lim : v1[1], v1[2] > lim ? lim : v1[2])
                end
                T1[k + 1] = v1
            end
        end
    end
end

function verify_layer3_pair(D2::Int, L::Int, m::Int, u_mid::RB, u_half::RB, c_rat::Vector{RB}, blks_rat::Vector{Matrix{RB}})
    z0 = BigInt(0) // BigInt(1)
    lag_ch = laguerre_cheb_on_interval(D2, u_mid, u_half)
    p_ch_rat = fill(z0, D2 + 1)
    for k in 0:D2
        ck = c_rat[k + 1]
        for j in 1:length(lag_ch[k + 1]); p_ch_rat[j] += ck * lag_ch[k + 1][j]; end
    end
    e_m92 = iv_exp(iv_from_frac(BigInt(-9) // BigInt(2)))
    p_ch_iv = Iv[iv_mul(e_m92, iv_from_frac(v)) for v in p_ch_rat]
    b_iv = Iv[iv_from_frac(blks_rat[1][1, j + 1]) for j in 1:m]
    A_sum = fill(z0, m, m)
    for l in 0:L
        M = blks_rat[l + 1]; off = l == 0 ? 1 : 0
        for i in 1:m, j in 1:m; A_sum[i, j] += M[i + off, j + off]; end
    end
    g_ch_rat = fill(z0, 2 * m - 1); h2 = BigInt(1) // BigInt(2)
    for i in 0:(m - 1), j in 0:(m - 1)
        hv = A_sum[i + 1, j + 1] * h2
        g_ch_rat[i + j + 1] += hv; g_ch_rat[abs(i - j) + 1] += hv
    end
    g_ch_iv = Iv[iv_from_frac(v) for v in g_ch_rat]
    exp_slope_iv = iv_from_frac((BigInt(1) // BigInt(4)) * u_half)
    T0 = fill(ZIV, D2 + 1); T1 = fill(ZIV, D2 + 1)

    function eval_pair(t_iv::Iv, need_deriv::Bool)
        cheb_T_d01!(T0, T1, t_iv, D2 + 1, need_deriv)
        pval = ZIV; pd = ZIV
        @inbounds for j in 1:(D2 + 1)
            pval = iv_add(pval, iv_mul(p_ch_iv[j], T0[j]))
            if need_deriv; pd = iv_add(pd, iv_mul(p_ch_iv[j], T1[j])); end
        end
        bval = ZIV; bd = ZIV
        @inbounds for j in 1:m
            bval = iv_add(bval, iv_mul(b_iv[j], T0[j]))
            if need_deriv; bd = iv_add(bd, iv_mul(b_iv[j], T1[j])); end
        end
        gval = ZIV; gd = ZIV
        @inbounds for j in 1:length(g_ch_iv)
            gval = iv_add(gval, iv_mul(g_ch_iv[j], T0[j]))
            if need_deriv; gd = iv_add(gd, iv_mul(g_ch_iv[j], T1[j])); end
        end
        ex = iv_exp(iv_mul(exp_slope_iv, iv_add(t_iv, (ONE, ONE))))
        two_ex = iv_scale_int(ex, 2)
        val = iv_add(iv_add(pval, iv_mul(two_ex, bval)), gval)
        if !need_deriv; return (val, ZIV); end
        dv = iv_add(iv_add(pd, iv_mul(two_ex, iv_add(iv_mul(exp_slope_iv, bval), bd))), gd)
        return (val, dv)
    end

    stack = Tuple{Int128, Int128, Int}[(-ONE, ONE, 0)]
    leaves = 0; max_ub = -(Int128(1) << 120)
    while !isempty(stack)
        t0, t1, dep = pop!(stack)
        tm = (t0 + t1) >> 1
        h = (tm - t0) >= (t1 - tm) ? (tm - t0) : (t1 - tm)
        fm, _ = eval_pair((tm, tm), false)
        if fm[1] >= 0; fail("Layer 3 F_pair non-negative witness point found"); end
        _, dv = eval_pair((t0, t1), true)
        ub = Base.Checked.checked_add(fm[2], mul_up(iv_abs_max(dv), h))
        if ub < 0
            leaves += 1
            if ub > max_ub; max_ub = ub; end
            continue
        end
        if dep >= 24; fail("Layer 3 F_pair B&B depth exceeded"); end
        push!(stack, (t0, tm, dep + 1))
        push!(stack, (tm, t1, dep + 1))
    end
    return (leaves, max_ub)
end

# ---------------- Pure-Integer 80-Bit Degree-3 Taylor Model (TM3) ----------------

const TM3_MONOS = (
    (0,0,0),
    (1,0,0), (0,1,0), (0,0,1),
    (2,0,0), (1,1,0), (1,0,1), (0,2,0), (0,1,1), (0,0,2),
    (3,0,0), (2,1,0), (2,0,1), (1,2,0), (1,1,1), (1,0,2),
    (0,3,0), (0,2,1), (0,1,2), (0,0,3),
)

function build_tm3_tables()
    idx_map = Dict{Tuple{Int,Int,Int}, Int}()
    for (i, mo) in enumerate(TM3_MONOS); idx_map[mo] = i; end
    keep = [Tuple{Int,Int}[] for _ in 1:20]
    tail = Tuple{Int,Int}[]
    for (i, (p1,q1,r1)) in enumerate(TM3_MONOS)
        for (j, (p2,q2,r2)) in enumerate(TM3_MONOS)
            if p1+q1+r1+p2+q2+r2 <= 3
                push!(keep[idx_map[(p1+p2, q1+q2, r1+r2)]], (i, j))
            else
                push!(tail, (i, j))
            end
        end
    end
    pq_list = Tuple{Int,Int,Int}[]
    pq_idx = fill(0, 4, 4)
    for p in 0:3, q in 0:(3-p)
        push!(pq_list, (p, q, idx_map[(p, q, 0)]))
        pq_idx[p + 1, q + 1] = idx_map[(p, q, 0)]
    end
    perm_uwv = Int[idx_map[(p, r, q)] for (p, q, r) in TM3_MONOS]
    perm_vwu_src = Int[idx_map[(q, r, p)] for (p, q, r) in TM3_MONOS]
    return (keep, tail, pq_list, pq_idx, perm_uwv, perm_vwu_src)
end

const TM3_KEEP, TM3_TAIL, TM3_PQ, TM3_PQ_IDX, TM3_PERM_UWV, TM3_PERM_VWU_SRC = build_tm3_tables()
const HALF_IV = (ONE >> 1, ONE >> 1)
const SIXTH_IV = iv_from_frac(BigInt(1) // BigInt(6))
const RSQ_C1 = (-(ONE >> 1), -(ONE >> 1))
const RSQ_C2 = iv_from_frac(BigInt(3) // BigInt(8))
const RSQ_C3 = iv_from_frac(BigInt(-5) // BigInt(16))
const RSQ_35_128 = iv_from_frac(BigInt(35) // BigInt(128))
const BETA_IV = (ONE >> 2, ONE >> 2)

struct TM3
    c::Vector{Iv}
    rem::Int128
end

function tm3_const(val::Iv)::TM3
    c = fill(ZIV, 20); c[1] = val; return TM3(c, Int128(0))
end

function tm3_var(mid::Iv, rad::Int128, axis::Int)::TM3
    c = fill(ZIV, 20); c[1] = mid; c[1 + axis] = (rad, rad); return TM3(c, Int128(0))
end

function tm3_add(a::TM3, b::TM3)::TM3
    out = Vector{Iv}(undef, 20)
    @inbounds for i in 1:20; out[i] = iv_add(a.c[i], b.c[i]); end
    return TM3(out, a.rem + b.rem)
end

function tm3_sub(a::TM3, b::TM3)::TM3
    out = Vector{Iv}(undef, 20)
    @inbounds for i in 1:20; out[i] = iv_sub(a.c[i], b.c[i]); end
    return TM3(out, a.rem + b.rem)
end

function tm3_scale(a::TM3, s::Iv)::TM3
    out = Vector{Iv}(undef, 20)
    @inbounds for i in 1:20; out[i] = iv_mul(a.c[i], s); end
    return TM3(out, mul_up(a.rem, iv_abs_max(s)))
end

@inline function tm3_poly_bound(c::Vector{Iv})::Int128
    s = Int128(0); @inbounds for i in 1:20; s += iv_abs_max(c[i]); end; return s
end

@inline function tm3_nonconst_bound(c::Vector{Iv})::Int128
    s = Int128(0); @inbounds for i in 2:20; s += iv_abs_max(c[i]); end; return s
end

function tm3_mul(a::TM3, b::TM3)::TM3
    out = Vector{Iv}(undef, 20); ca = a.c; cb = b.c
    @inbounds for k in 1:20
        s = ZIV
        for (i, j) in TM3_KEEP[k]
            ai = ca[i]; bj = cb[j]
            if (ai[1] != 0 || ai[2] != 0) && (bj[1] != 0 || bj[2] != 0)
                s = iv_add(s, iv_mul(ai, bj))
            end
        end
        out[k] = s
    end
    tail = Int128(0)
    @inbounds for (i, j) in TM3_TAIL
        ai = ca[i]; bj = cb[j]
        if (ai[1] != 0 || ai[2] != 0) && (bj[1] != 0 || bj[2] != 0)
            tail += mul_up(iv_abs_max(ai), iv_abs_max(bj))
        end
    end
    ba = tm3_poly_bound(ca); bb = tm3_poly_bound(cb)
    return TM3(out, tail + mul_up(ba, b.rem) + mul_up(bb, a.rem) + mul_up(a.rem, b.rem))
end

function tm3_exp(a::TM3)
    a0 = a.c[1]; yc = copy(a.c); yc[1] = ZIV
    y = TM3(yc, a.rem)
    delta = tm3_nonconst_bound(a.c) + a.rem
    if delta > (Int128(4) << BITS); return nothing; end
    y2 = tm3_mul(y, y); y3 = tm3_mul(y2, y)
    out = Vector{Iv}(undef, 20)
    @inbounds for i in 1:20
        base = i == 1 ? (ONE, ONE) : ZIV
        out[i] = iv_add(iv_add(base, yc[i]), iv_add(iv_mul(HALF_IV, y2.c[i]), iv_mul(SIXTH_IV, y3.c[i])))
    end
    ed_hi = iv_exp((delta, delta))[2]
    d2 = mul_up(delta, delta); d4 = mul_up(d2, d2)
    tail = cdiv128(mul_up(ed_hi, d4), Int128(24))
    rem_in = a.rem + cdiv128(y2.rem, Int128(2)) + cdiv128(y3.rem, Int128(6)) + tail
    return tm3_scale(TM3(out, rem_in), iv_exp(a0))
end

function tm3_rsqrt(a::TM3)
    a0 = a.c[1]
    if a0[1] <= 0; return nothing; end
    inv_a0 = iv_div((ONE, ONE), a0)
    zc = copy(a.c); zc[1] = ZIV
    z = tm3_scale(TM3(zc, a.rem), inv_a0)
    rho = tm3_nonconst_bound(z.c) + z.rem
    if rho >= (ONE - (ONE >> 4)); return nothing; end
    z2 = tm3_mul(z, z); z3 = tm3_mul(z2, z)
    out = Vector{Iv}(undef, 20)
    @inbounds for i in 1:20
        base = i == 1 ? (ONE, ONE) : ZIV
        out[i] = iv_add(iv_add(base, iv_mul(RSQ_C1, z.c[i])), iv_add(iv_mul(RSQ_C2, z2.c[i]), iv_mul(RSQ_C3, z3.c[i])))
    end
    omr = (ONE - rho, ONE - rho)
    omr4 = iv_sq(iv_sq(omr))
    denom = iv_mul(omr4, iv_sqrt(omr))
    rho2 = mul_up(rho, rho); rho4 = mul_up(rho2, rho2)
    tail = iv_div(iv_mul(RSQ_35_128, (rho4, rho4)), denom)[2]
    rem_in = cdiv128(z.rem, Int128(2)) + cdiv128(Int128(3) * z2.rem, Int128(8)) + cdiv128(Int128(5) * z3.rem, Int128(16)) + tail
    rsq0 = iv_div((ONE, ONE), iv_sqrt(a0))
    return tm3_scale(TM3(out, rem_in), rsq0)
end

function tm3_upper_and_splits(tm::TM3)
    c = tm.c; ub = c[1][2] + tm.rem
    s1 = Int128(0); s2 = Int128(0); s3 = Int128(0)
    @inbounds for (li, qi, ax) in ((2, 5, 1), (3, 8, 2), (4, 10, 3))
        gabs = iv_abs_max(c[li]); qh = c[qi][2]
        if qh >= 0
            contrib = gabs + qh
        else
            k = -qh
            if gabs <= Int128(2) * k
                contrib = Int128(-fld(-(BigInt(gabs) * BigInt(gabs)), BigInt(4) * BigInt(k)))
            else
                contrib = gabs - k
            end
        end
        ub += contrib
        sc = gabs + (qh > 0 ? qh : Int128(0))
        if ax == 1; s1 += sc; elseif ax == 2; s2 += sc; else; s3 += sc; end
    end
    @inbounds for i in (6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20)
        p, q, r = TM3_MONOS[i]; cu = iv_abs_max(c[i])
        ub += cu; d = Int128(p + q + r)
        s1 += fld(cu * Int128(p), d); s2 += fld(cu * Int128(q), d); s3 += fld(cu * Int128(r), d)
    end
    return (ub, s1, s2, s3)
end

function cheb_scaled_table(t_mid::Iv, h_t::Iv, m::Int)::Matrix{Iv}
    M = fill(ZIV, m, m); M[1, 1] = (ONE, ONE)
    if m >= 2; M[2, 1] = t_mid; M[2, 2] = h_t; end
    a0 = iv_scale_int(t_mid, 2); a1 = iv_scale_int(h_t, 2)
    @inbounds for k in 2:(m - 1)
        for p in 1:(k + 1)
            v = p <= k ? iv_mul(a0, M[k, p]) : ZIV
            if p > 1; v = iv_add(v, iv_mul(a1, M[k, p - 1])); end
            if p <= k - 1; v = iv_sub(v, M[k - 1, p]); end
            M[k + 1, p] = v
        end
    end
    return M
end

function P_taylor_table(tau_mid::Iv, L::Int)::Matrix{Iv}
    U = fill(ZIV, L + 1, L + 1); U[1, 1] = (ONE, ONE)
    a0 = iv_scale_int(tau_mid, 2); a1 = (Int128(2) * ONE, Int128(2) * ONE)
    if L >= 1; U[2, 1] = a0; U[2, 2] = a1; end
    @inbounds for l in 2:L
        for r in 1:(l + 1)
            v = r <= l ? iv_mul(a0, U[l, r]) : ZIV
            if r > 1; v = iv_add(v, iv_mul(a1, U[l, r - 1])); end
            if r <= l - 1; v = iv_sub(v, U[l - 1, r]); end
            U[l + 1, r] = v
        end
    end
    @inbounds for l in 1:L
        for r in 1:(l + 1); U[l + 1, r] = iv_div_int(U[l + 1, r], l + 1); end
    end
    return U
end

function eval_ktilde_tm3(tau_tm::TM3, alpha::Matrix{Iv}, beta_t::Matrix{Iv}, L::Int, m::Int, A_sub::Vector{Matrix{Int128}}, A_abs_sum::Vector{Int128})
    tau0 = tau_tm.c[1]; dtc = copy(tau_tm.c); dtc[1] = ZIV
    dt = TM3(dtc, tau_tm.rem)
    dt_bound = tm3_nonconst_bound(tau_tm.c) + tau_tm.rem
    if dt_bound > (ONE >> 1); return nothing; end
    dt2 = tm3_mul(dt, dt); dt3 = tm3_mul(dt2, dt)
    gamma = P_taylor_table(tau0, L)
    dt_pows = Vector{Int128}(undef, L + 1); dt_pows[1] = ONE
    @inbounds for r in 2:(L + 1); dt_pows[r] = mul_up(dt_pows[r - 1], dt_bound); end

    a_suf = zeros(Int128, 5, m)
    b_suf = zeros(Int128, 5, m)
    @inbounds for k in 0:4
        for i in (k + 1):m
            sa = Int128(0); sb = Int128(0)
            for p in (k + 1):i
                sa += iv_abs_max(alpha[i, p])
                sb += iv_abs_max(beta_t[i, p])
            end
            a_suf[k + 1, i] = sa
            b_suf[k + 1, i] = sb
        end
    end

    M_c = [fill(ZIV, 20) for _ in 1:4]
    M_rem = zeros(Int128, 4)
    rmax = L >= 3 ? 4 : (L + 1)
    G = Matrix{Iv}(undef, m, m)
    Bp = Vector{Iv}(undef, m)

    @inbounds for r in 0:(rmax - 1)
        d_r = 3 - r
        for i in 1:m, j in i:m
            lo = (Int128(0), UInt128(0)); hi = (Int128(0), UInt128(0))
            for l in (r + 1):(L + 1)
                k = A_sub[l][i, j]
                if k != 0
                    g0, g1 = gamma[l, r + 1]
                    if k >= 0
                        lo = sadd256(lo, smul256(k, g0)); hi = sadd256(hi, smul256(k, g1))
                    else
                        lo = sadd256(lo, smul256(k, g1)); hi = sadd256(hi, smul256(k, g0))
                    end
                end
            end
            gij = (sfloor_shr80(lo), sceil_shr80(hi))
            G[i, j] = gij
            G[j, i] = gij
        end

        s_rem = Int128(0)
        Mr = M_c[r + 1]
        p_lim = (d_r + 1) < m ? (d_r + 1) : m
        for p in 0:(p_lim - 1)
            for j in 1:m
                lo = (Int128(0), UInt128(0)); hi = (Int128(0), UInt128(0))
                for i in (p + 1):m
                    a0, a1 = alpha[i, p + 1]; g0, g1 = G[i, j]
                    if (a0 != 0 || a1 != 0) && (g0 != 0 || g1 != 0)
                        p1 = smul256(a0, g0); p2 = smul256(a0, g1); p3 = smul256(a1, g0); p4 = smul256(a1, g1)
                        mn = slt256(p1, p2) ? p1 : p2
                        if slt256(p3, mn); mn = p3; end; if slt256(p4, mn); mn = p4; end
                        mx = slt256(p2, p1) ? p1 : p2
                        if slt256(mx, p3); mx = p3; end; if slt256(mx, p4); mx = p4; end
                        lo = sadd256(lo, mn); hi = sadd256(hi, mx)
                    end
                end
                Bp[j] = (sfloor_shr80(lo), sceil_shr80(hi))
            end

            q_max = d_r - p
            q_lim = (q_max + 1) < m ? (q_max + 1) : m
            for q in 0:(q_lim - 1)
                lo = (Int128(0), UInt128(0)); hi = (Int128(0), UInt128(0))
                for j in (q + 1):m
                    a0, a1 = Bp[j]; b0, b1 = beta_t[j, q + 1]
                    if (a0 != 0 || a1 != 0) && (b0 != 0 || b1 != 0)
                        p1 = smul256(a0, b0); p2 = smul256(a0, b1); p3 = smul256(a1, b0); p4 = smul256(a1, b1)
                        mn = slt256(p1, p2) ? p1 : p2
                        if slt256(p3, mn); mn = p3; end; if slt256(p4, mn); mn = p4; end
                        mx = slt256(p2, p1) ? p1 : p2
                        if slt256(mx, p3); mx = p3; end; if slt256(mx, p4); mx = p4; end
                        lo = sadd256(lo, mn); hi = sadd256(hi, mx)
                    end
                end
                Mr[TM3_PQ_IDX[p + 1, q + 1]] = (sfloor_shr80(lo), sceil_shr80(hi))
            end

            q_cut = q_max + 1
            if q_cut < m
                for j in (q_cut + 1):m
                    s_rem += mul_up(iv_abs_max(Bp[j]), b_suf[q_cut + 1, j])
                end
            end
        end

        p_cut = d_r + 1
        if p_cut < m
            for i in (p_cut + 1):m
                ai_suf = a_suf[p_cut + 1, i]
                if ai_suf != 0
                    row_acc = Int128(0)
                    for j in 1:m
                        row_acc += mul_up(iv_abs_max(G[i, j]), b_suf[1, j])
                    end
                    s_rem += mul_up(ai_suf, row_acc)
                end
            end
        end

        M_rem[r + 1] = s_rem
    end

    rem_tail_r = Int128(0)
    if L >= 4
        a_max = Int128(0); b_max = Int128(0)
        @inbounds for i in 1:m
            if a_suf[1, i] > a_max; a_max = a_suf[1, i]; end
            if b_suf[1, i] > b_max; b_max = b_suf[1, i]; end
        end
        ab_max = mul_up(a_max, b_max)
        @inbounds for l in 4:L
            pr_tail = Int128(0)
            for r in 4:l
                pr_tail += mul_up(iv_abs_max(gamma[l + 1, r + 1]), dt_pows[r + 1])
            end
            rem_tail_r += mul_up(A_abs_sum[l + 1], mul_up(ab_max, pr_tail))
        end
    end

    res = TM3(M_c[1], M_rem[1] + rem_tail_r)
    res = tm3_add(res, tm3_mul(TM3(M_c[2], M_rem[2]), dt))
    res = tm3_add(res, tm3_mul(TM3(M_c[3], M_rem[3]), dt2))
    res = tm3_add(res, tm3_mul(TM3(M_c[4], M_rem[4]), dt3))
    return res
end

# ---------------- Layer 4: 3D All-Short Cyclic TM3 B&B ----------------

function verify_layer4_short(L::Int, m::Int, rho0::RB, rho1::RB, u_mid::RB, u_half::RB, A_sub::Vector{Matrix{Int128}})
    A_abs_sum = Int128[checked_A_abs_sum(Al) for Al in A_sub]
    rho0_iv = iv_from_frac(rho0); rho1_iv = iv_from_frac(rho1)
    u_mid_iv = iv_from_frac(u_mid); inv_u_half = iv_from_frac((BigInt(1) // BigInt(1)) / u_half)
    u_lo = rho0_iv[1]; u_hi = rho1_iv[2]

    stack = Tuple{Int128, Int128, Int128, Int128, Int128, Int128, Int}[(u_lo, u_hi, u_lo, u_hi, u_lo, u_hi, 0)]
    leaves = 0; pruned = 0; iters = 0; max_ub = -(Int128(1) << 120)

    while !isempty(stack)
        iters += 1
        if (iters & 0xfff) == 0; GC.gc(false); end
        u0, u1, v0, v1, w0, w1, dep = pop!(stack)
        if u0 > v1 || v0 > w1 || u0 > w1; pruned += 1; continue; end
        if v0 < u0; v0 = u0; end; if w0 < v0; w0 = v0; end
        if v1 > w1; v1 = w1; end; if u1 > v1; u1 = v1; end
        if u0 > u1 || v0 > v1 || w0 > w1; pruned += 1; continue; end

        um = (u0 + u1) >> 1; hu = (um - u0) >= (u1 - um) ? (um - u0) : (u1 - um)
        vm = (v0 + v1) >> 1; hv = (vm - v0) >= (v1 - vm) ? (vm - v0) : (v1 - vm)
        wm = (w0 + w1) >> 1; hw = (wm - w0) >= (w1 - wm) ? (wm - w0) : (w1 - wm)

        au = cheb_scaled_table(iv_mul(iv_sub((um, um), u_mid_iv), inv_u_half), iv_mul((hu, hu), inv_u_half), m)
        av = cheb_scaled_table(iv_mul(iv_sub((vm, vm), u_mid_iv), inv_u_half), iv_mul((hv, hv), inv_u_half), m)
        aw = cheb_scaled_table(iv_mul(iv_sub((wm, wm), u_mid_iv), inv_u_half), iv_mul((hw, hw), inv_u_half), m)

        function one_term(am::Int128, ha::Int128, bm::Int128, hb::Int128, cm::Int128, hc::Int128, ta::Matrix{Iv}, tb::Matrix{Iv})
            a_tm = tm3_var((am, am), ha, 1); b_tm = tm3_var((bm, bm), hb, 2); c_tm = tm3_var((cm, cm), hc, 3)
            rsq = tm3_rsqrt(tm3_mul(a_tm, b_tm))
            if rsq === nothing; return nothing; end
            tau = tm3_scale(tm3_mul(tm3_sub(tm3_add(a_tm, b_tm), c_tm), rsq), HALF_IV)
            kt = eval_ktilde_tm3(tau, ta, tb, L, m, A_sub, A_abs_sum)
            if kt === nothing; return nothing; end
            ec = tm3_exp(tm3_scale(tm3_var(iv_sub((cm, cm), (wm, wm)), hc, 3), BETA_IV))
            if ec === nothing; return nothing; end
            return tm3_mul(ec, kt)
        end

        t1 = one_term(um, hu, vm, hv, wm, hw, au, av)
        t2 = t1 !== nothing ? one_term(um, hu, wm, hw, vm, hv, au, aw) : nothing
        t3 = t2 !== nothing ? one_term(vm, hv, wm, hw, um, hu, av, aw) : nothing

        if t1 === nothing || t2 === nothing || t3 === nothing
            if dep >= 44; fail("Layer 4 Short TM3 B&B depth exceeded"); end
            if hu >= hv && hu >= hw
                push!(stack, (u0, um, v0, v1, w0, w1, dep + 1)); push!(stack, (um, u1, v0, v1, w0, w1, dep + 1))
            elseif hv >= hw
                push!(stack, (u0, u1, v0, vm, w0, w1, dep + 1)); push!(stack, (u0, u1, vm, v1, w0, w1, dep + 1))
            else
                push!(stack, (u0, u1, v0, v1, w0, wm, dep + 1)); push!(stack, (u0, u1, v0, v1, wm, w1, dep + 1))
            end
            continue
        end

        c_sum = Vector{Iv}(undef, 20)
        @inbounds for i in 1:20
            c_sum[i] = iv_add(iv_add(t1.c[i], t2.c[TM3_PERM_UWV[i]]), t3.c[TM3_PERM_VWU_SRC[i]])
        end
        res = TM3(c_sum, t1.rem + t2.rem + t3.rem)
        if c_sum[1][1] >= 0; fail("Layer 4 Short non-negative witness point found"); end

        ub, sc1, sc2, sc3 = tm3_upper_and_splits(res)
        if ub < 0
            leaves += 1
            if ub > max_ub; max_ub = ub; end
            continue
        end
        if dep >= 44; fail("Layer 4 Short TM3 B&B depth exceeded"); end

        if res.rem * Int128(4) > (sc1 + sc2 + sc3)
            wu = u1 - u0; wv = v1 - v0; ww = w1 - w0
            if wu >= wv && wu >= ww && wu > 1
                push!(stack, (u0, um, v0, v1, w0, w1, dep + 1)); push!(stack, (um, u1, v0, v1, w0, w1, dep + 1))
            elseif wv >= ww && wv > 1
                push!(stack, (u0, u1, v0, vm, w0, w1, dep + 1)); push!(stack, (u0, u1, vm, v1, w0, w1, dep + 1))
            else
                push!(stack, (u0, u1, v0, v1, w0, wm, dep + 1)); push!(stack, (u0, u1, v0, v1, wm, w1, dep + 1))
            end
        elseif sc1 >= sc2 && sc1 >= sc3 && (u1 - u0) > 1
            push!(stack, (u0, um, v0, v1, w0, w1, dep + 1)); push!(stack, (um, u1, v0, v1, w0, w1, dep + 1))
        elseif sc2 >= sc3 && (v1 - v0) > 1
            push!(stack, (u0, u1, v0, vm, w0, w1, dep + 1)); push!(stack, (u0, u1, vm, v1, w0, w1, dep + 1))
        else
            push!(stack, (u0, u1, v0, v1, w0, wm, dep + 1)); push!(stack, (u0, u1, v0, v1, wm, w1, dep + 1))
        end
    end
    return (leaves, pruned, max_ub)
end

# ---------------- Layer 5: 3D Boundary-Conforming Far TM3 B&B ----------------

function verify_layer5_far(L::Int, m::Int, rho0::RB, rho1::RB, u_mid::RB, u_half::RB, A_sub::Vector{Matrix{Int128}})
    A_abs_sum = Int128[checked_A_abs_sum(Al) for Al in A_sub]
    rho0_iv = iv_from_frac(rho0); rho1_iv = iv_from_frac(rho1)
    u_mid_iv = iv_from_frac(u_mid); inv_u_half = iv_from_frac((BigInt(1) // BigInt(1)) / u_half)
    u_lo = rho0_iv[1]; u_hi = rho1_iv[2]

    stack = Tuple{Int128, Int128, Int128, Int128, Int128, Int128, Int}[(u_lo, u_hi, u_lo, u_hi, Int128(0), ONE, 0)]
    leaves = 0; pruned = 0; iters = 0; max_ub = -(Int128(1) << 120)

    while !isempty(stack)
        iters += 1
        if (iters & 0xfff) == 0; GC.gc(false); end
        u0, u1, v0, v1, s0, s1, dep = pop!(stack)
        if u0 > v1; pruned += 1; continue; end
        if v0 < u0; v0 = u0; end; if u1 > v1; u1 = v1; end
        if u0 > u1 || v0 > v1; pruned += 1; continue; end

        um = (u0 + u1) >> 1; hu = (um - u0) >= (u1 - um) ? (um - u0) : (u1 - um)
        vm = (v0 + v1) >> 1; hv = (vm - v0) >= (v1 - vm) ? (vm - v0) : (v1 - vm)
        sm = (s0 + s1) >> 1; hs = (sm - s0) >= (s1 - sm) ? (sm - s0) : (s1 - sm)

        au = cheb_scaled_table(iv_mul(iv_sub((um, um), u_mid_iv), inv_u_half), iv_mul((hu, hu), inv_u_half), m)
        av = cheb_scaled_table(iv_mul(iv_sub((vm, vm), u_mid_iv), inv_u_half), iv_mul((hv, hv), inv_u_half), m)
        u_tm = tm3_var((um, um), hu, 1); v_tm = tm3_var((vm, vm), hv, 2); s_tm = tm3_var((sm, sm), hs, 3)

        rsq = tm3_rsqrt(tm3_mul(u_tm, v_tm))
        if rsq === nothing
            if dep >= 44; fail("Layer 5 Far TM3 B&B depth exceeded"); end
            if hu >= hv
                push!(stack, (u0, um, v0, v1, s0, s1, dep + 1)); push!(stack, (um, u1, v0, v1, s0, s1, dep + 1))
            else
                push!(stack, (u0, u1, v0, vm, s0, s1, dep + 1)); push!(stack, (u0, u1, vm, v1, s0, s1, dep + 1))
            end
            continue
        end

        tmax_tm = tm3_scale(tm3_mul(tm3_sub(tm3_add(u_tm, v_tm), tm3_const(rho1_iv)), rsq), HALF_IV)
        span_tm = tm3_add(tmax_tm, tm3_const((ONE, ONE)))
        tau_tm = tm3_add(tm3_const((-ONE, -ONE)), tm3_mul(s_tm, span_tm))
        res = eval_ktilde_tm3(tau_tm, au, av, L, m, A_sub, A_abs_sum)
        if res === nothing
            if dep >= 44; fail("Layer 5 Far TM3 B&B depth exceeded"); end
            wu = u1 - u0; wv = v1 - v0; ws = (s1 - s0) * Int128(24)
            if ws >= wu && ws >= wv && (s1 - s0) > 1
                push!(stack, (u0, u1, v0, v1, s0, sm, dep + 1)); push!(stack, (u0, u1, v0, v1, sm, s1, dep + 1))
            elseif wu >= wv && (u1 - u0) > 1
                push!(stack, (u0, um, v0, v1, s0, s1, dep + 1)); push!(stack, (um, u1, v0, v1, s0, s1, dep + 1))
            else
                push!(stack, (u0, u1, v0, vm, s0, s1, dep + 1)); push!(stack, (u0, u1, vm, v1, s0, s1, dep + 1))
            end
            continue
        end

        if res.c[1][1] >= 0; fail("Layer 5 Far non-negative witness point found"); end

        ub, sc1, sc2, sc3 = tm3_upper_and_splits(res)
        if ub < 0
            leaves += 1
            if ub > max_ub; max_ub = ub; end
            continue
        end
        if dep >= 44; fail("Layer 5 Far TM3 B&B depth exceeded"); end

        if res.rem * Int128(4) > (sc1 + sc2 + sc3)
            wu = u1 - u0; wv = v1 - v0; ws = (s1 - s0) * Int128(24)
            if ws >= wu && ws >= wv && (s1 - s0) > 1
                push!(stack, (u0, u1, v0, v1, s0, sm, dep + 1)); push!(stack, (u0, u1, v0, v1, sm, s1, dep + 1))
            elseif wu >= wv && (u1 - u0) > 1
                push!(stack, (u0, um, v0, v1, s0, s1, dep + 1)); push!(stack, (um, u1, v0, v1, s0, s1, dep + 1))
            else
                push!(stack, (u0, u1, v0, vm, s0, s1, dep + 1)); push!(stack, (u0, u1, vm, v1, s0, s1, dep + 1))
            end
        elseif sc3 >= sc1 && sc3 >= sc2 && (s1 - s0) > 1
            push!(stack, (u0, u1, v0, v1, s0, sm, dep + 1)); push!(stack, (u0, u1, v0, v1, sm, s1, dep + 1))
        elseif sc1 >= sc2 && (u1 - u0) > 1
            push!(stack, (u0, um, v0, v1, s0, s1, dep + 1)); push!(stack, (um, u1, v0, v1, s0, s1, dep + 1))
        else
            push!(stack, (u0, u1, v0, vm, s0, s1, dep + 1)); push!(stack, (u0, u1, vm, v1, s0, s1, dep + 1))
        end
    end
    return (leaves, pruned, max_ub)
end

# ---------------- Master Certificate Replay ----------------

function verify_cert_object(cert, run_heavy::Bool=true)
    if !(cert isa Dict{String, Any}); fail("certificate root must be JSON object"); end
    if Set{String}(collect(keys(cert))) != EXPECTED_TOP_KEYS; fail("unexpected or missing top-level certificate keys"); end
    if cert["schema_version"] != EXPECTED_SCHEMA; fail("schema_version mismatch"); end
    if cert["wr_id"] != BigInt(87) || cert["constant_id"] != "C_36a" || cert["direction"] != "UB"
        fail("wrong WR metadata")
    end
    if cert["unconditional"] !== true; fail("unconditional flag must be true"); end
    if cert["dimension"] != BigInt(4); fail("dimension must be 4"); end
    if cert["interval_bits"] != BigInt(BITS); fail("interval_bits must be 80"); end

    sota_ref = cert["sota_reference"]
    if !(sota_ref isa Dict{String, Any}); fail("missing sota_reference"); end
    sota_sha = sha256_str(canonical_json_str(sota_ref))
    if sota_sha != EXPECTED_SOTA_SHA256 || cert["sota_reference_sha256"] != EXPECTED_SOTA_SHA256
        fail("sota_reference SHA-256 mismatch")
    end
    sota_val = require_frac_pair(get(sota_ref, "sota_value_exact", nothing), "sota_value_exact")

    rho0 = require_frac_pair(cert["rho0_exact"], "rho0_exact")
    r_s = require_frac_pair(cert["r_s_exact"], "r_s_exact")
    R_rat = require_frac_pair(cert["R_ratio_exact"], "R_ratio_exact")
    R_s = require_frac_pair(cert["R_s_exact"], "R_s_exact")
    rho1 = require_frac_pair(cert["rho1_exact"], "rho1_exact")
    beta = require_frac_pair(cert["beta_exact"], "beta_exact")
    if rho0 != (BigInt(9) // BigInt(1)) || r_s != (BigInt(3) // BigInt(1)) || beta != (BigInt(1) // BigInt(4))
        fail("unsupported geometry constants (require rho0=9, r_s=3, beta=1/4)")
    end
    if !(BigInt(1) // BigInt(1) < R_rat < BigInt(2) // BigInt(1))
        fail("R/r must satisfy 1 < R/r < 2 for pure-tetrahedron all-short domain")
    end
    if R_s != r_s * R_rat || rho1 != R_s * R_s; fail("inconsistent R_s / rho1 geometry"); end

    D2 = require_int(cert["D2"], "D2")
    L = require_int(cert["L"], "L")
    m = require_int(cert["m_radial"], "m_radial")
    den_bits = require_int(cert["coeff_den_bits"], "coeff_den_bits")
    if D2 < 5 || D2 > 127 || (D2 & 1) != 1 || L < 1 || L > 64 || m < 2 || m > 32
        fail("invalid basis degrees (D2 odd in [5, 127], L in [1, 64], m in [2, 32])")
    end
    if den_bits < 16 || den_bits > BITS; fail("coeff_den_bits out of [16, 80]"); end
    DEN = BigInt(1) << den_bits
    shift_up = BITS - den_bits

    c_num = cert["c_laguerre_num"]
    if !(c_num isa Vector{Any}) || length(c_num) != D2 + 1; fail("c_laguerre_num length mismatch"); end
    c_ints = BigInt[require_bigint(v, "c_laguerre_num") for v in c_num]
    alt_sum = BigInt(0)
    for k in 0:D2; alt_sum += ((k & 1) == 0 ? c_ints[k + 1] : -c_ints[k + 1]); end
    if alt_sum != DEN; fail("Laguerre Fourier normalization Q(0) == 1 violated"); end
    c_rat = RB[v // DEN for v in c_ints]

    A_raw = cert["A_blocks_num"]
    if !(A_raw isa Vector{Any}) || length(A_raw) != L + 1; fail("A_blocks_num length mismatch"); end
    blks_rat = Vector{Matrix{RB}}()
    A_sub_int = Vector{Matrix{Int128}}()
    for l in 0:L
        sz = l == 0 ? (m + 1) : m
        blk = A_raw[l + 1]
        if !(blk isa Vector{Any}) || length(blk) != sz; fail("A_blocks_num block row count mismatch"); end
        M_rat = Matrix{RB}(undef, sz, sz)
        for i in 1:sz
            row = blk[i]
            if !(row isa Vector{Any}) || length(row) != sz; fail("A_blocks_num block col count mismatch"); end
            for j in 1:sz; M_rat[i, j] = require_bigint(row[j], "A_entry") // DEN; end
        end
        push!(blks_rat, M_rat)
        off = l == 0 ? 1 : 0
        sub_m = Matrix{Int128}(undef, m, m)
        for i in 1:m, j in 1:m
            v = require_bigint(blk[i + off][j + off], "A_entry")
            if shift_up < 0 || shift_up > 64; fail("invalid A_entry scaling shift"); end
            magnitude_cap = BigInt(1) << (100 - shift_up)
            if abs(v) > magnitude_cap; fail("A_entry magnitude exceeds safe pre-shift cap"); end
            sub_m[i, j] = checked_i128(v << shift_up, "scaled A_entry")
        end
        push!(A_sub_int, sub_m)
    end

    exact_bound = (BigInt(81) // BigInt(128)) * (sum(c_rat) + blks_rat[1][1, 1])
    claimed_ub = require_frac_pair(cert["claimed_bound_exact"], "claimed_bound_exact")
    if !(exact_bound <= claimed_ub < sota_val); fail("exact_bound <= claimed_bound_exact < sota_value_exact failed"); end

    min_pivot = exact_ldlt_pd(blks_rat[1])
    for l in 2:(L + 1)
        mp = exact_ldlt_pd(blks_rat[l])
        if mp < min_pivot; min_pivot = mp; end
    end

    lag = laguerre_monomials(D2)
    z0 = BigInt(0) // BigInt(1)
    P_rat = fill(z0, D2 + 1); Q_rat = fill(z0, D2 + 1)
    for k in 0:D2
        ck = c_rat[k + 1]; qk = (k & 1) == 0 ? ck : -ck
        for j in 1:length(lag[k + 1])
            P_rat[j] += ck * lag[k + 1][j]; Q_rat[j] += qk * lag[k + 1][j]
        end
    end
    Q_int = poly_to_prim_int(Q_rat); P_int = poly_to_prim_int(P_rat)
    P_sh = poly_shift_rational(P_int, numerator(rho1), denominator(rho1))
    if Q_int[1] <= 0 || Q_int[end] <= 0; fail("Layer 2 Q(0) or leading coeff not positive"); end
    rq, len_q = sturm_roots_on_pos_ray(Q_int)
    if rq != 0; fail("Layer 2 Q(w) has positive real root"); end
    if P_sh[1] >= 0 || P_sh[end] >= 0; fail("Layer 2 P(rho1) or leading coeff not negative"); end
    rp, len_p = sturm_roots_on_pos_ray(P_sh)
    if rp != 0; fail("Layer 2 P(z) has real root on (rho1, inf)"); end

    u_mid = (rho1 + rho0) * (BigInt(1) // BigInt(2))
    u_half = (rho1 - rho0) * (BigInt(1) // BigInt(2))
    pair_leaves, pair_max_ub = verify_layer3_pair(D2, L, m, u_mid, u_half, c_rat, blks_rat)

    if !run_heavy
        return (A_sub_int=A_sub_int, P_sh=P_sh, rho0=rho0, rho1=rho1, R_rat=R_rat, u_mid=u_mid, u_half=u_half, L=L, m=m)
    end

    short_leaves, short_pruned, short_max_ub = verify_layer4_short(L, m, rho0, rho1, u_mid, u_half, A_sub_int)
    far_leaves, far_pruned, far_max_ub = verify_layer5_far(L, m, rho0, rho1, u_mid, u_half, A_sub_int)

    return (
        exact_bound=exact_bound, claimed_ub=claimed_ub, sota_val=sota_val,
        min_pivot=min_pivot, sturm_q_len=len_q, sturm_p_len=len_p,
        pair_leaves=pair_leaves, pair_max_ub=pair_max_ub,
        short_leaves=short_leaves, short_pruned=short_pruned, short_max_ub=short_max_ub,
        far_leaves=far_leaves, far_pruned=far_pruned, far_max_ub=far_max_ub,
        A_sub_int=A_sub_int, P_sh=P_sh, rho0=rho0, rho1=rho1, R_rat=R_rat, u_mid=u_mid, u_half=u_half, L=L, m=m,
    )
end

# ---------------- 22 Built-In Negative Controls ----------------

function expect_fail(fn::Function, label::String)
    try
        fn()
    catch err
        if err isa VerificationError; return true; end
        rethrow(err)
    end
    fail("negative control FAILED to reject: " * label)
end

function run_negative_controls(cert::Dict{String, Any}, ctx)::Int
    n_passed = 0
    expect_fail(() -> parse_strict_json(Vector{UInt8}(codeunits("{\"x\": 1.25}"))), "NC01_float"); n_passed += 1
    expect_fail(() -> parse_strict_json(Vector{UInt8}(codeunits("{\"x\": 1e5}"))), "NC02_exp"); n_passed += 1
    expect_fail(() -> parse_strict_json(Vector{UInt8}(codeunits("{\"a\":1,\"a\":2}"))), "NC03_dup"); n_passed += 1
    expect_fail(() -> parse_strict_json(Vector{UInt8}(codeunits("{\"a\":1} junk"))), "NC04_trailing"); n_passed += 1
    expect_fail(() -> parse_strict_json(UInt8[0x7b,0x22,0x61,0x22,0x3a,0x22,0x01,0x22,0x7d]), "NC05_ctrl"); n_passed += 1
    expect_fail(() -> parse_strict_json(Vector{UInt8}(codeunits("{\"a\":00}"))), "NC06_leadzero"); n_passed += 1

    bad = copy(cert); bad["extra_key"] = BigInt(1)
    expect_fail(() -> verify_cert_object(bad, false), "NC07_extra_key"); n_passed += 1
    bad = copy(cert); bad["schema_version"] = "wrong_v1"
    expect_fail(() -> verify_cert_object(bad, false), "NC08_schema"); n_passed += 1
    bad = copy(cert); bad["unconditional"] = false
    expect_fail(() -> verify_cert_object(bad, false), "NC09_uncond"); n_passed += 1
    bad = copy(cert); sr = copy(cert["sota_reference"]); sr["competing_open_prs"] = BigInt(1); bad["sota_reference"] = sr
    expect_fail(() -> verify_cert_object(bad, false), "NC10_sota_pin"); n_passed += 1
    bad = copy(cert); bad["claimed_bound_exact"] = Any[BigInt(633175978821), BigInt(1000000000000)]
    expect_fail(() -> verify_cert_object(bad, false), "NC11_not_beating_sota"); n_passed += 1
    bad = copy(cert); bad["claimed_bound_exact"] = Any[BigInt(630000000), BigInt(1000000000)]
    expect_fail(() -> verify_cert_object(bad, false), "NC12_overclaim"); n_passed += 1
    bad = copy(cert); cn = copy(cert["c_laguerre_num"]); cn[1] = cn[1] + BigInt(1); bad["c_laguerre_num"] = cn
    expect_fail(() -> verify_cert_object(bad, false), "NC13_norm"); n_passed += 1

    clone_blks(A) = Any[Any[Any[x for x in r] for r in blk] for blk in A]
    db = Int(cert["coeff_den_bits"])

    bad = copy(cert); blks = clone_blks(cert["A_blocks_num"]); blks[2][1][2] = blks[2][1][2] + BigInt(1); bad["A_blocks_num"] = blks
    expect_fail(() -> verify_cert_object(bad, false), "NC14_asym"); n_passed += 1
    bad = copy(cert); blks = clone_blks(cert["A_blocks_num"]); blks[3][1][1] = blks[3][1][1] - (BigInt(1) << db); bad["A_blocks_num"] = blks
    expect_fail(() -> verify_cert_object(bad, false), "NC15_non_psd"); n_passed += 1

    bad = copy(cert); cn = copy(cert["c_laguerre_num"])
    delta = cn[end] + (BigInt(1) << (db - 10))
    cn[end] = cn[end] - delta; cn[1] = cn[1] - delta
    bad["c_laguerre_num"] = cn
    expect_fail(() -> verify_cert_object(bad, false), "NC16_sturm_Q"); n_passed += 1

    P_bad_sh = copy(ctx.P_sh)
    s_psh = sum(P_bad_sh)
    P_bad_sh[2] = P_bad_sh[2] + (s_psh < 0 ? -s_psh : s_psh) + BigInt(1)
    expect_fail(() -> begin
        if P_bad_sh[1] >= 0 || P_bad_sh[end] >= 0; fail("Layer 2 P_bad positive"); end
        rb, _ = sturm_roots_on_pos_ray(P_bad_sh)
        if rb != 0; fail("Layer 2 P_bad has root"); end
    end, "NC17_sturm_P"); n_passed += 1

    bad = copy(cert); blks = clone_blks(cert["A_blocks_num"]); blks[1][2][2] = blks[1][2][2] + (BigInt(1) << db); bad["A_blocks_num"] = blks
    expect_fail(() -> verify_cert_object(bad, false), "NC18_pair_psd"); n_passed += 1

    A_bad = Matrix{Int128}[copy(M) for M in ctx.A_sub_int]
    A_bad[1][1, 1] += ONE
    expect_fail(() -> verify_layer4_short(ctx.L, ctx.m, ctx.rho0, ctx.rho1, ctx.u_mid, ctx.u_half, A_bad), "NC19_short"); n_passed += 1
    expect_fail(() -> verify_layer5_far(ctx.L, ctx.m, ctx.rho0, ctx.rho1, ctx.u_mid, ctx.u_half, A_bad), "NC20_far"); n_passed += 1

    expect_fail(() -> iv_div((ONE, ONE), (Int128(-1), Int128(1))), "NC21_div_zero"); n_passed += 1
    expect_fail(() -> iv_sqrt((Int128(-1), ONE)), "NC22_neg_sqrt"); n_passed += 1

    bad = deepcopy(cert)
    bad["A_blocks_num"][1][2][2] = bad["A_blocks_num"][1][2][2] + (BigInt(1) << 92)
    expect_fail(() -> verify_cert_object(bad, false), "NC23_A_entry_preshift_cap"); n_passed += 1
    return n_passed
end

function fmt_dec(fr::RB, digits::Int=12)::String
    neg = fr < 0
    a = neg ? -fr : fr
    scale = BigInt(10) ^ digits
    val = fld(numerator(a) * scale, denominator(a))
    ip = fld(val, scale)
    fp = rem(val, scale)
    return (neg ? "-" : "") * string(ip) * "." * lpad(string(fp), digits, '0')
end

function main()
    if length(ARGS) != 1
        write(stdout, "REJECTED: usage: verify_c36a_ub_engine2.jl <cert.json>\n")
        exit(1)
    end
    try
        sha256_self_test()
        raw = read(ARGS[1])
        cert_sha = sha256_bytes(raw)
        cert = parse_strict_json(raw)
        res = verify_cert_object(cert, true)
        n_nc = run_negative_controls(cert, res)
        margin = res.sota_val - res.claimed_ub
        lines = String[
            "WR87_C36A_UB_CERTIFIED",
            "CERT_SHA256=" * cert_sha,
            "SOTA_REF_SHA256=" * EXPECTED_SOTA_SHA256,
            "UNCONDITIONAL=true",
            "GEOMETRY=rho0:9,R_ratio:" * string(numerator(res.R_rat)) * "/" * string(denominator(res.R_rat)) * ",rho1:" * string(numerator(res.rho1)) * "/" * string(denominator(res.rho1)) * ",beta:1/4",
            "BASIS=D2:" * string(cert["D2"]) * ",L:" * string(cert["L"]) * ",m:" * string(cert["m_radial"]) * ",DEN_BITS:" * string(cert["coeff_den_bits"]),
            "EXACT_BOUND_DEC=" * fmt_dec(res.exact_bound, 12),
            "CLAIMED_BOUND_EXACT=" * string(numerator(res.claimed_ub)) * "/" * string(denominator(res.claimed_ub)),
            "CLAIMED_BOUND_DEC=" * fmt_dec(res.claimed_ub, 12),
            "SOTA_BOUND_EXACT=" * string(numerator(res.sota_val)) * "/" * string(denominator(res.sota_val)),
            "MARGIN_VS_SOTA_EXACT=" * string(numerator(margin)) * "/" * string(denominator(margin)),
            "MARGIN_VS_SOTA_DEC=" * fmt_dec(margin, 12),
            "LAYER1_LDLT_BLOCKS=" * string(Int(cert["L"]) + 1) * ",MIN_PIVOT_DEC=" * fmt_dec(res.min_pivot, 12),
            "LAYER2_STURM_Q_ROOTS=0,SEQ=" * string(res.sturm_q_len) * ",P_ROOTS=0,SEQ=" * string(res.sturm_p_len),
            "LAYER3_PAIR_LEAVES=" * string(res.pair_leaves) * ",MAX_UB_INT=" * string(res.pair_max_ub),
            "LAYER4_SHORT_LEAVES=" * string(res.short_leaves) * ",PRUNED=" * string(res.short_pruned) * ",MAX_UB_INT=" * string(res.short_max_ub),
            "LAYER5_FAR_LEAVES=" * string(res.far_leaves) * ",PRUNED=" * string(res.far_pruned) * ",MAX_UB_INT=" * string(res.far_max_ub),
            "NEGATIVE_CONTROLS=" * string(n_nc) * "/23",
            "STATUS=PASS",
        ]
        write(stdout, join(lines, "\n") * "\n")
    catch err
        if err isa VerificationError
            write(stdout, "REJECTED: " * err.msg * "\n")
            exit(1)
        else
            write(stdout, "REJECTED: unexpected error: " * string(typeof(err)) * "\n")
            exit(1)
        end
    end
end

main()
