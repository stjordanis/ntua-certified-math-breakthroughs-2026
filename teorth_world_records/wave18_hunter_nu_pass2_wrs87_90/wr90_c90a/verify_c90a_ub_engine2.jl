# Pure Base Julia 1.12.7 Engine 2 Independent Verifier for WR #90 (C_90a UB <= 13080)
# Zero using/import, zero @assert, zero floats, NIST FIPS 180-4 SHA-256 (20/20 self-tests),
# strict RFC-8259 zero-float JSON parser, canonical SHA-256 pinning for sota_reference,
# upstream_bridge, and sonny_schedule (both 256-bit MPFR and Arb endpoints),
# exact Shearer Q_U/W(T), exact cubic tail majorant T_3 <= L_tail_hi,
# 2D (31, 10^7] + P0-conditional (D2, D3) tilted cubic averaging with global exact rational
# interval envelope over (0, infinity), additional 31-smooth excluded divisor credit
# E(10^10 < n <= 3*10^12), exact W(supp R_0)-weighted dual Q2/Q3 peeling over 13081..13099,
# and 22 built-in negative controls. Bit-identical stdout to Engine 1 Python.

const EXPECTED_SCHEMA = "wr90_c90a_ub_v1"
const EXPECTED_SOTA_SHA256 = "7e599594dcd6ebe022e5e6e632e7ee75a19a6c62d65d476d18bb3c37773c229d"
const EXPECTED_BRIDGE_SHA256 = "ee0ff6c6d0be6a2c002e66bea4407e9fc2d155062d64b54e84763c1ab942b14e"
const EXPECTED_SCHEDULE_SHA256 = "306c62605c4e2a6ba1a7bd9ca2f1dc9c3b94e4e6f59c6c4f43629b9d59c0eec7"

const RB = Rational{BigInt}
const Z0 = RB(BigInt(0), BigInt(1))
const Z1 = RB(BigInt(1), BigInt(1))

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
            b = raw[pos]
            if b == 0x22; pos += 1; return String(take!(out))
            elseif b == 0x5c
                pos += 1
                if pos > n; fail("unterminated escape"); end
                e = raw[pos]; pos += 1
                if e == 0x22; write(out, '"')
                elseif e == 0x5c; write(out, '\\')
                elseif e == 0x2f; write(out, '/')
                elseif e == 0x62; write(out, '\b')
                elseif e == 0x66; write(out, '\f')
                elseif e == 0x6e; write(out, '\n')
                elseif e == 0x72; write(out, '\r')
                elseif e == 0x74; write(out, '\t')
                elseif e == 0x75
                    if pos + 3 > n; fail("truncated unicode escape"); end
                    code = (hex_val(raw[pos]) << 12) | (hex_val(raw[pos + 1]) << 8) | (hex_val(raw[pos + 2]) << 4) | hex_val(raw[pos + 3])
                    pos += 4
                    if 55296 <= code <= 57343; fail("surrogate code point rejected"); end
                    write(out, Char(code))
                else; fail("invalid escape sequence")
                end
            elseif b < 0x20; fail("unescaped control character in string")
            else; write(out, b); pos += 1
            end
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
        else; fail("invalid number")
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
        if b == 0x22; return parse_str()
        elseif b == 0x7b
            pos += 1; skip_ws()
            obj = Dict{String, Any}()
            if pos <= n && raw[pos] == 0x7d; pos += 1; return obj; end
            while true
                skip_ws(); k = parse_str()
                if haskey(obj, k); fail("duplicate JSON key: " * k); end
                skip_ws()
                if pos > n || raw[pos] != 0x3a; fail("expected colon"); end
                pos += 1; obj[k] = parse_val(depth + 1); skip_ws()
                if pos > n; fail("unterminated object"); end
                if raw[pos] == 0x7d; pos += 1; return obj; end
                if raw[pos] != 0x2c; fail("expected comma in object"); end
                pos += 1
            end
        elseif b == 0x5b
            pos += 1; skip_ws(); arr = Any[]
            if pos <= n && raw[pos] == 0x5d; pos += 1; return arr; end
            while true
                push!(arr, parse_val(depth + 1)); skip_ws()
                if pos > n; fail("unterminated array"); end
                if raw[pos] == 0x5d; pos += 1; return arr; end
                if raw[pos] != 0x2c; fail("expected comma in array"); end
                pos += 1
            end
        elseif b == 0x74
            if pos + 3 <= n && raw[pos:(pos + 3)] == UInt8['t', 'r', 'u', 'e']; pos += 4; return true; end
            fail("invalid literal")
        elseif b == 0x66
            if pos + 4 <= n && raw[pos:(pos + 4)] == UInt8['f', 'a', 'l', 's', 'e']; pos += 5; return false; end
            fail("invalid literal")
        elseif b == 0x6e
            if pos + 3 <= n && raw[pos:(pos + 3)] == UInt8['n', 'u', 'l', 'l']; pos += 4; return nothing; end
            fail("invalid literal")
        elseif b == 0x2d || (0x30 <= b <= 0x39); return parse_int()
        else; fail("unexpected character in JSON")
        end
    end
    val = parse_val(0); skip_ws()
    if pos != n + 1; fail("trailing garbage in JSON"); end
    return val
end

function canon_json_str(s::String)::String
    io = IOBuffer(); write(io, '"'); hex = "0123456789abcdef"
    for ch in s
        o = Int(ch)
        if ch == '"'; write(io, "\\\"")
        elseif ch == '\\'; write(io, "\\\\")
        elseif ch == '\b'; write(io, "\\b")
        elseif ch == '\f'; write(io, "\\f")
        elseif ch == '\n'; write(io, "\\n")
        elseif ch == '\r'; write(io, "\\r")
        elseif ch == '\t'; write(io, "\\t")
        elseif o < 32 || o > 126
            write(io, "\\u")
            write(io, hex[((o >> 12) & 0x0f) + 1]); write(io, hex[((o >> 8) & 0x0f) + 1])
            write(io, hex[((o >> 4) & 0x0f) + 1]); write(io, hex[(o & 0x0f) + 1])
        else; write(io, ch)
        end
    end
    write(io, '"'); return String(take!(io))
end

function canon_json(v)::String
    if v === nothing; return "null"
    elseif v isa Bool; return v ? "true" : "false"
    elseif v isa Integer; return string(v)
    elseif v isa String; return canon_json_str(v)
    elseif v isa Vector
        io = IOBuffer(); write(io, '[')
        for i in eachindex(v)
            if i > 1; write(io, ','); end
            write(io, canon_json(v[i]))
        end
        write(io, ']'); return String(take!(io))
    elseif v isa Dict
        ks = sort!(collect(keys(v))); io = IOBuffer(); write(io, '{')
        for i in eachindex(ks)
            if i > 1; write(io, ','); end
            write(io, canon_json_str(ks[i])); write(io, ':'); write(io, canon_json(v[ks[i]]))
        end
        write(io, '}'); return String(take!(io))
    else; fail("unsupported canonical JSON type")
    end
end

# ---------------- Exact Arithmetic Helpers ----------------

is_strict_int(x) = (x isa BigInt) || (x isa Int)
rb_int(k::Integer)::RB = RB(BigInt(k), BigInt(1))
rb_frac(a::Integer, b::Integer)::RB = RB(BigInt(a), BigInt(b))

function is_all_digits(s::AbstractString)::Bool
    if isempty(s); return false; end
    for c in s
        if c < '0' || c > '9'; return false; end
    end
    return true
end

function parse_pos_int_str(s, label::String)::BigInt
    if !(s isa String) || !is_all_digits(s); fail("invalid integer string for " * label); end
    return parse(BigInt, s)
end

@inline ceil_div(a::BigInt, b::BigInt)::BigInt = fld(a + b - BigInt(1), b)
@inline ceil_div_u128(a::UInt128, b::UInt128)::UInt128 = div(a + b - UInt128(1), b)

const M64 = UInt128(0xffffffffffffffff)

@inline function umul256(a::UInt128, b::UInt128)::Tuple{UInt128, UInt128}
    a0 = a & M64; a1 = a >> 64
    b0 = b & M64; b1 = b >> 64
    p00 = a0 * b0
    p01 = a0 * b1
    p10 = a1 * b0
    p11 = a1 * b1
    mid1 = (p00 >> 64) + (p01 & M64) + (p10 & M64)
    lo = (p00 & M64) | (mid1 << 64)
    hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid1 >> 64)
    return (hi, lo)
end

@inline function uadd256(ah::UInt128, al::UInt128, bh::UInt128, bl::UInt128)::Tuple{UInt128, UInt128}
    nl = al + bl
    carry = nl < al ? UInt128(1) : UInt128(0)
    return (ah + bh + carry, nl)
end

# Exact floor((num_hi * 2^128 + num_lo) / den) where quotient < 2^64 (here < 2^60)!
# Uses pure 256-bit binary long division in <= 61 iterations, ZERO heap allocations!
@inline function udiv_shift_floor(num::UInt128, shift::Int, den_h::UInt128, den_l::UInt128)::UInt128
    # Computes floor((num << shift) / (den_h * 2^128 + den_l)) assuming num < den!
    rh = UInt128(0); rl = num
    q = UInt128(0)
    for _ in 1:shift
        # r <<= 1
        rh = (rh << 1) | (rl >> 127)
        rl = rl << 1
        q = q << 1
        if rh > den_h || (rh == den_h && rl >= den_l)
            borrow = rl < den_l ? UInt128(1) : UInt128(0)
            rl = rl - den_l
            rh = rh - den_h - borrow
            q |= UInt128(1)
        end
    end
    return q
end

function bit_len_big(x::BigInt)::Int
    if x <= 0; return 0; end
    return Base.ndigits(x; base=2)
end

function fmt_fixed12_floor(fr::RB)::String
    val = fld(numerator(fr) * BigInt(1000000000000), denominator(fr))
    neg = val < 0
    if neg; val = -val; end
    whole = div(val, BigInt(1000000000000))
    frac = rem(val, BigInt(1000000000000))
    return (neg ? "-" : "") * string(whole) * "." * lpad(string(frac), 12, '0')
end

function fmt_fixed12_ceil(fr::RB)::String
    num = numerator(fr) * BigInt(1000000000000)
    den = denominator(fr)
    val = num >= 0 ? div(num + den - BigInt(1), den) : -div(-num, den)
    neg = val < 0
    if neg; val = -val; end
    whole = div(val, BigInt(1000000000000))
    frac = rem(val, BigInt(1000000000000))
    return (neg ? "-" : "") * string(whole) * "." * lpad(string(frac), 12, '0')
end

# ---------------- Prime Sieve & Schedule ----------------

function sieve_primes_up_to(limit::Int)::Vector{Int}
    sieve = trues(limit + 1)
    sieve[1] = false # 0
    sieve[2] = false # 1
    r_lim = isqrt(limit)
    for r in 2:r_lim
        if sieve[r + 1]
            @inbounds for m in (r * r):r:limit
                sieve[m + 1] = false
            end
        end
    end
    cnt = count(sieve)
    out = Vector{Int}(undef, cnt)
    k = 1
    @inbounds for i in 2:limit
        if sieve[i + 1]
            out[k] = i
            k += 1
        end
    end
    return out
end

function build_schedule(sc::Dict{String, Any}, all_primes::Vector{Int})
    P0 = Int[Int(x) for x in sc["P0"]]
    if P0 != [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]; fail("unexpected P0"); end
    pi_P1 = Int(sc["pi_P1"])
    if length(all_primes) != pi_P1 || pi_P1 != 664579; fail("pi(10^7) mismatch"); end
    if all_primes[1:11] != P0; fail("sieve prefix mismatch"); end
    P_R = Int(sc["P_R"])
    deltas_num = Int[Int(x) for x in sc["deltas_num"]]
    d_scale = Int(sc["delta_scale"])
    mid_breaks = Int[Int(x) for x in sc["mid_breaks"]]
    mid_dnum = Int[Int(x) for x in sc["mid_deltas_num"]]
    mid_dden = Int(sc["mid_deltas_den"])
    if length(deltas_num) != Int(sc["deltas_count"]) || length(deltas_num) != 21210
        fail("deltas_count mismatch")
    end

    n_gt = length(all_primes) - 11
    primes_gt31 = all_primes[12:end]
    a_arr = Vector{Int}(undef, n_gt)
    b_arr = Vector{Int}(undef, n_gt)
    band = 1
    fin_idx = 1
    for idx in 1:n_gt
        p = primes_gt31[idx]
        if p <= P_R
            a = deltas_num[fin_idx]
            b = d_scale
            fin_idx += 1
        else
            while band <= length(mid_breaks) && mid_breaks[band] < p
                band += 1
            end
            if band > length(mid_breaks); fail("prime exceeds mid_breaks"); end
            a = mid_dnum[band]
            b = mid_dden
        end
        if !(0 < a < b && Int128(b - a) * Int128(p) > Int128(b))
            fail("invalid distortion at prime " * string(p))
        end
        a_arr[idx] = a
        b_arr[idx] = b
    end
    if fin_idx - 1 != length(deltas_num); fail("unused finite deltas"); end
    return primes_gt31, a_arr, b_arr
end

# ---------------- Exact Dusart & Tail Domain Checks ----------------

function exp_ub(x::RB, k::Int)::RB
    term = Z1
    val = Z1
    for j in 1:k
        term = term * x // rb_int(j)
        val += term
    end
    rem_den = Z1 - x // rb_int(k + 2)
    if rem_den <= Z0; fail("exp_ub truncation invalid"); end
    return val + term * x // rb_int(k + 1) // rem_den
end

function verify_dusart_and_tail_domain(sc::Dict{String, Any})
    d = rb_frac(sc["delta_tail_num"], sc["delta_tail_den"])
    n = BigInt(sc["pi_P1"])
    if !(Z0 < d < Z1 && n == 664579); fail("tail domain invalid"); end
    x1 = rb_frac(sc["dusart_x1_num"], sc["dusart_x1_den"])
    y1 = rb_frac(sc["dusart_y1_num"], sc["dusart_y1_den"])
    if !(exp_ub(x1, Int(sc["dusart_k1"])) < y1); fail("Dusart log log N check failed"); end
    if !(exp_ub(y1, Int(sc["dusart_k2"])) < rb_int(n)); fail("Dusart log N check failed"); end
    if !(y1 + x1 - Z1 > rb_int(15) + RB(BigInt(1), n)); fail("Dusart prime lower bound failed"); end
    k_c = Z1 // (Z1 - d)
    if !(rb_frac(7001, 1000) * k_c < rb_int(30)); fail("cubic growth exponent invalid"); end
    exp2 = rb_frac(3001, 15000) * k_c
    if !(exp2 < Z1); fail("quadratic growth exponent invalid"); end
    u2_tail = Z1 // (rb_int(4) * d * (Z1 - d) * rb_int(225) * rb_int(n) * (Z1 - exp2))
    if !(u2_tail < rb_frac(1, 50000000)); fail("quadratic tail budget exceeded"); end
    u3_tail = (rb_int(4) * k_c) // (rb_int(27) * d * d * rb_int(225) * (rb_int(30) - rb_frac(7001, 1000) * k_c) * rb_int(n * n))
    return d, k_c, u3_tail
end

# ---------------- Exact Shearer Q_U and Weights W(T) ----------------

function compute_shearer_exact(K_parent::Int, P0::Vector{Int})
    n_p0 = length(P0)
    size = 1 << n_p0
    w = fill(Z0, size) # 1-based: index b+1 represents mask b
    for b in 1:(size - 1)
        pr = BigInt(1)
        for i in 0:(n_p0 - 1)
            if ((b >> i) & 1) != 0
                pr *= BigInt(P0[i + 1] - 1)
            end
        end
        w[b + 1] = RB(BigInt(1), pr)
    end
    for n in 2:(K_parent - 1)
        mask = 0
        m = n
        for i in 0:(n_p0 - 1)
            q = P0[i + 1]
            if m % q == 0
                mask |= (1 << i)
                while m % q == 0; m = div(m, q); end
            end
        end
        if m == 1
            w[mask + 1] -= RB(BigInt(1), BigInt(n))
        end
    end
    for v in w
        if v < Z0; fail("negative Shearer activity"); end
    end

    Q = fill(Z0, size)
    Q[1] = Z1
    for b in 1:(size - 1)
        bl = 8 * sizeof(Int) - leading_zeros(b)
        top_bit = 1 << (bl - 1)
        rest = b ⊻ top_bit
        v = Q[rest + 1]
        r = rest
        while true
            v -= w[(b ⊻ r) + 1] * Q[r + 1]
            if r == 0; break; end
            r = (r - 1) & rest
        end
        Q[b + 1] = v
    end
    for v in Q
        if v <= Z0; fail("Shearer positivity failed"); end
    end

    dens = Z1
    for q in P0
        dens *= rb_frac(q - 1, q)
    end

    W_vec = fill(Z0, size)
    law = fill(Z0, size)
    mass = Z0
    for t in 0:(size - 1)
        b = size - 1 - t
        v = Q[b + 1]
        prefix = Z1
        for i in 0:(n_p0 - 1)
            if ((t >> i) & 1) != 0; break; end
            q = P0[i + 1]
            prefix *= rb_frac(q - 1, q)
            v -= (Q[(b ⊻ (1 << i)) + 1] - Q[b + 1]) // (prefix * rb_int(q))
        end
        if v <= Z0 || v > Z1; fail("invalid Shearer weight W(T)"); end
        W_vec[t + 1] = v
        pr_t = BigInt(1)
        for i in 0:(n_p0 - 1)
            if ((t >> i) & 1) != 0; pr_t *= BigInt(P0[i + 1] - 1); end
        end
        law[t + 1] = v * RB(BigInt(1), pr_t) * dens
        mass += law[t + 1]
    end
    if mass != Q[size]; fail("Shearer total mass identity failed"); end
    return Q[size], W_vec, law, dens
end

# ---------------- Exact Cubic Tail Majorant T_3 <= L_tail_hi ----------------

function compute_cubic_majorant(sc::Dict{String, Any}, primes_gt31::Vector{Int}, a_arr::Vector{Int}, b_arr::Vector{Int}, law::Vector{RB})
    P0 = Int[Int(x) for x in sc["P0"]]
    m3_p0 = Z0
    w_part = RB[Z0, Z0, Z0, Z0]
    for t in 0:(length(law) - 1)
        val = law[t + 1]
        for i in 0:(length(P0) - 1)
            if ((t >> i) & 1) != 0
                q = BigInt(P0[i + 1])
                val *= RB(8 * q * q * q - 5 * q * q + 4 * q - 1, (q - 1)^3)
            end
        end
        m3_p0 += val
        has2 = (t & 1) != 0 ? 1 : 0
        has3 = (t & 2) != 0 ? 2 : 0
        w_part[(has2 | has3) + 1] += val
    end

    scale_shift = 512
    x = ceil_div(numerator(m3_p0) << scale_shift, denominator(m3_p0))
    for idx in eachindex(primes_gt31)
        p = Int128(primes_gt31[idx])
        a = Int128(a_arr[idx])
        b = Int128(b_arr[idx])
        qm1 = p - Int128(1)
        cube = (b - a) * qm1 * qm1 * qm1
        num = cube + b * (Int128(7) * p * p - Int128(2) * p + Int128(1))
        x = ceil_div(x * BigInt(num), BigInt(cube))
        if (idx & 0x7fff) == 0; GC.gc(false); end
    end

    d = rb_frac(sc["delta_tail_num"], sc["delta_tail_den"])
    k_c = Z1 // (Z1 - d)
    n_pi = BigInt(sc["pi_P1"])
    m3_ub = RB(x, BigInt(1) << scale_shift)
    t3 = (rb_int(4) * k_c * m3_ub) // (rb_int(27) * d * d * rb_int(225) * (rb_int(30) - rb_frac(7001, 1000) * k_c) * rb_int(n_pi * n_pi))
    return t3, m3_p0, w_part
end

# ---------------- Novel 2D + P0-Conditional (D2, D3) Tilted Cubic Averaging ----------------

function phi_rat_ub(y_int::BigInt, xL_n::BigInt, xL_d::BigInt, xR_n::BigInt, xR_d::BigInt)::Tuple{BigInt, BigInt}
    if y_int * xL_d <= xL_n
        return (BigInt(0), BigInt(1))
    end
    if BigInt(2) * y_int * xR_d <= BigInt(3) * xR_n && BigInt(2) * y_int * xL_d >= BigInt(3) * xL_n
        return (BigInt(1), BigInt(1))
    end
    if BigInt(2) * y_int * xL_d < BigInt(3) * xL_n
        A = y_int * xL_d
        B = xL_n
    else
        A = y_int * xR_d
        B = xR_n
    end
    if A <= B
        return (BigInt(0), BigInt(1))
    end
    return (BigInt(27) * (A - B) * B * B, BigInt(4) * A * A * A)
end

function floor_ladder_idx(num::BigInt, den::BigInt, M_sub::Int, E_min::Int, E_max::Int, n_iv::Int)::Int
    if num <= 0; return -1; end
    ev = bit_len_big(num) - bit_len_big(den)
    if ev >= 0
        if num < (den << ev); ev -= 1
        elseif num >= (den << (ev + 1)); ev += 1
        end
    else
        if (num << (-ev)) < den; ev -= 1
        elseif (num << (-ev - 1)) >= den; ev += 1
        end
    end
    if ev < E_min; return -1; end
    if ev >= E_max; return n_iv; end
    jv = if ev >= 0
        Int(fld(num * BigInt(M_sub), den << ev)) - M_sub
    else
        Int(fld((num << (-ev)) * BigInt(M_sub), den)) - M_sub
    end
    if jv < 0; jv = 0
    elseif jv >= M_sub; jv = M_sub - 1
    end
    return (ev - E_min) * M_sub + jv # 0-based index matching Python
end

function convolve_env_with_Dq(env_in::Vector{UInt128}, q::Int, d_max::Int, S_bits::Int, M_sub::Int, E_min::Int, E_max::Int, n_iv::Int, tail_x_lo::UInt128)::Vector{UInt128}
    S_t = UInt128(1) << S_bits
    S_t_big = BigInt(S_t)
    qb = BigInt(q)
    denom_M = BigInt(8) * qb^3 - BigInt(5) * qb^2 + BigInt(4) * qb - BigInt(1)
    q_m1_4 = (qb - BigInt(1))^4
    probs = Tuple{Int, UInt128}[]
    tot_p = UInt128(0)
    q_pow = qb
    for d in 2:d_max
        db = BigInt(d)
        pr_lo = UInt128(div(S_t_big * q_m1_4 * (db * db * db), q_pow * denom_M))
        push!(probs, (d, pr_lo))
        tot_p += pr_lo
        q_pow *= qb
    end
    miss_p = tot_p < S_t ? (S_t - tot_p) : UInt128(0)

    out = Vector{UInt128}(undef, n_iv)
    M_big = BigInt(M_sub)
    for e in E_min:(E_max - 1)
        base_idx = (e - E_min) * M_sub
        for j in 0:(M_sub - 1)
            idx = base_idx + j + 1
            if e >= 0
                xL_n = BigInt(M_sub + j) << e; xL_d = M_big
                xR_n = BigInt(M_sub + j + 1) << e; xR_d = M_big
            else
                xL_n = BigInt(M_sub + j); xL_d = M_big << (-e)
                xR_n = BigInt(M_sub + j + 1); xR_d = M_big << (-e)
            end
            acc = miss_p
            for (d, pr_lo) in probs
                db = BigInt(d)
                k1 = floor_ladder_idx(xL_n, xL_d * db, M_sub, E_min, E_max, n_iv)
                k2 = floor_ladder_idx(xR_n, xR_d * db, M_sub, E_min, E_max, n_iv)
                mxv = UInt128(0)
                if k1 < 0
                    mxv = tail_x_lo
                    k1 = 0
                end
                if k2 >= n_iv; k2 = n_iv - 1; end
                @inbounds for kk in k1:k2
                    v = env_in[kk + 1]
                    if v > mxv; mxv = v; end
                end
                acc += (pr_lo * mxv + S_t - UInt128(1)) >> S_bits
            end
            out[idx] = acc
        end
        GC.gc(false)
    end
    return out
end

function compute_exact_tilted_rho(params::Dict{String, Any}, primes_gt31::Vector{Int}, a_arr::Vector{Int}, b_arr::Vector{Int}, m3_p0::RB, w_part::Vector{RB})
    S_bits_raw = get(params, "tilt_scale_bits", nothing)
    if !is_strict_int(S_bits_raw) || !(BigInt(32) <= S_bits_raw <= BigInt(62)); fail("tilt_scale_bits must be in [32, 62]"); end
    S_bits = Int(S_bits_raw)
    S_t = UInt128(1) << S_bits
    S_t_big = BigInt(S_t)
    raw_t = (
        get(params, "tilt_mid_split_prime", nothing),
        get(params, "tilt_A_max_hi", nothing),
        get(params, "tilt_A_max", nothing),
        get(params, "tilt_B_max", nothing),
        get(params, "tilt_octave_subdivisions", nothing),
        get(params, "tilt_E_min", nothing),
        get(params, "tilt_E_max", nothing),
        get(params, "tilt_d2_max", nothing),
        get(params, "tilt_d3_max", nothing),
    )
    if !all(is_strict_int, raw_t); fail("tilted averaging support parameters must be integers"); end
    if !(BigInt(37) <= raw_t[1] <= BigInt(10)^7 && BigInt(0) <= raw_t[3] <= BigInt(64) && BigInt(0) <= raw_t[2] <= raw_t[3] && BigInt(0) <= raw_t[4] <= BigInt(32) && BigInt(1) <= raw_t[5] <= BigInt(1024) && BigInt(-64) <= raw_t[6] <= BigInt(-1) && BigInt(0) <= raw_t[7] <= BigInt(128) && BigInt(1) <= raw_t[8] <= BigInt(64) && BigInt(1) <= raw_t[9] <= BigInt(64))
        fail("tilted averaging support parameters out of range")
    end
    split_p, A_hi, A_max, B_max, M_sub, E_min, E_max, d2_max, d3_max = Int.(raw_t)
    if (BigInt(1) << A_max) * (BigInt(3)^B_max) * BigInt(d2_max) * BigInt(d3_max) >= (BigInt(1) << E_max)
        fail("E_max too small to cover full tilted averaging support")
    end

    p_hi = zeros(UInt128, A_hi + 1); p_hi[1] = S_t
    p_mid = zeros(UInt128, A_max + 1); p_mid[1] = S_t

    low_indices = Int[]
    for idx in eachindex(primes_gt31)
        q = primes_gt31[idx]
        if q <= 1000
            push!(low_indices, idx)
            continue
        end
        qu = UInt128(q); au = UInt128(a_arr[idx]); bu = UInt128(b_arr[idx])
        qm1 = qu - UInt128(1); qm1_3 = qm1 * qm1 * qm1
        # Exact zero-allocation 256-bit arithmetic!
        # M_num = (b - a)*(q - 1)^3 + b*(7q^2 - 2q + 1)  (<= 5.6e24 << 2^128)
        M_num = (bu - au) * qm1_3 + bu * (UInt128(7) * qu * qu - UInt128(2) * qu + UInt128(1))
        # z_red = (q - 1)^3 * (q*(b - a) - b)  (<= 5.6e31 << 2^128),  t_red = q * M_num  (<= 5.6e31 << 2^128)
        z_red = qm1_3 * (qu * (bu - au) - bu)
        t_red = qu * M_num
        # o = 8*b*(q - 1)^4  (<= 8e32 << 2^128),  t = q * t_red (256-bit!)
        o_u = UInt128(8) * bu * qm1_3 * qm1
        th, tl = umul256(qu, t_red)
        # Validate 0 < z and z + o < t (note z = q * z_red)
        zh, zl = umul256(qu, z_red)
        zoh, zol = uadd256(zh, zl, UInt128(0), o_u)
        if !(z_red > 0 && (zoh < th || (zoh == th && zol < tl)))
            fail("invalid tilted prime distribution")
        end
        u_lo = udiv_shift_floor(z_red, S_bits, UInt128(0), t_red)
        v_lo = udiv_shift_floor(o_u, S_bits, th, tl)
        if q > split_p
            @inbounds for j in (A_hi + 1):-1:2
                p_hi[j] = (p_hi[j] * u_lo + p_hi[j - 1] * v_lo) >> S_bits
            end
            p_hi[1] = (p_hi[1] * u_lo) >> S_bits
        else
            @inbounds for j in (A_max + 1):-1:2
                p_mid[j] = (p_mid[j] * u_lo + p_mid[j - 1] * v_lo) >> S_bits
            end
            p_mid[1] = (p_mid[1] * u_lo) >> S_bits
        end
    end

    p_1d = zeros(UInt128, A_max + 1)
    for i in 0:A_max
        vi = p_mid[i + 1]
        if vi == 0; continue; end
        j_lim = (i + A_hi <= A_max) ? A_hi : (A_max - i)
        for j in 0:j_lim
            vj = p_hi[j + 1]
            if vj != 0
                p_1d[i + j + 1] += (vi * vj) >> S_bits
            end
        end
    end

    grid = zeros(UInt128, A_max + 1, B_max + 1)
    for ai in 0:A_max
        grid[ai + 1, 1] = p_1d[ai + 1]
    end

    smooth_d = (
        (1, 0, 0), (2, 1, 0), (3, 0, 1), (4, 2, 0),
        (6, 1, 1), (8, 3, 0), (9, 0, 2), (12, 2, 1), (16, 4, 0),
    )
    for idx in low_indices
        q = primes_gt31[idx]; a = a_arr[idx]; b = b_arr[idx]
        qb = BigInt(q); ab = BigInt(a); bb = BigInt(b)
        qm1 = qb - BigInt(1); qm1_3 = qm1 * qm1 * qm1
        num_M = (bb - ab) * qm1_3 + bb * (BigInt(7) * qb * qb - BigInt(2) * qb + BigInt(1))
        trans = Tuple{Int, Int, UInt128}[]
        for (d, da, db) in smooth_d
            pr_lo = if d == 1
                UInt128(div(S_t_big * (qb * (bb - ab) - bb) * qm1_3, qb * num_M))
            else
                dd = BigInt(d)
                UInt128(div(S_t_big * bb * qm1_3 * qm1 * (dd * dd * dd), (qb^d) * num_M))
            end
            if pr_lo > 0
                push!(trans, (da, db, pr_lo))
            end
        end
        ng = zeros(UInt128, A_max + 1, B_max + 1)
        for ai in 0:A_max, bi in 0:B_max
            val = grid[ai + 1, bi + 1]
            if val == 0; continue; end
            for (da, db, pr_lo) in trans
                na = ai + da; nb = bi + db
                if na <= A_max && nb <= B_max
                    ng[na + 1, nb + 1] += (val * pr_lo) >> S_bits
                end
            end
        end
        grid = ng
    end

    tot_grid = UInt128(0)
    atoms = Tuple{BigInt, BigInt}[]
    for ai in 0:A_max
        p2 = BigInt(1) << ai
        p3 = BigInt(1)
        for bi in 0:B_max
            w = grid[ai + 1, bi + 1]
            if w > 0
                tot_grid += w
                push!(atoms, (p2 * p3, BigInt(w)))
            end
            p3 *= BigInt(3)
        end
    end
    if tot_grid > S_t; fail("tilted 2D mass exceeded 1"); end
    miss_grid = S_t - tot_grid

    n_iv = (E_max - E_min) * M_sub
    F_env = Vector{UInt128}(undef, n_iv)
    M_big = BigInt(M_sub)
    for e in E_min:(E_max - 1)
        base_idx = (e - E_min) * M_sub
        for j in 0:(M_sub - 1)
            idx = base_idx + j + 1
            if e >= 0
                xL_n = BigInt(M_sub + j) << e; xL_d = M_big
                xR_n = BigInt(M_sub + j + 1) << e; xR_d = M_big
            else
                xL_n = BigInt(M_sub + j); xL_d = M_big << (-e)
                xR_n = BigInt(M_sub + j + 1); xR_d = M_big << (-e)
            end
            acc = BigInt(0)
            for (y, w) in atoms
                if y * xL_d <= xL_n; continue; end
                pn, pd = phi_rat_ub(y, xL_n, xL_d, xR_n, xR_d)
                if pn > 0
                    acc += ceil_div(w * pn, pd)
                end
            end
            F_env[idx] = UInt128(acc)
        end
        GC.gc(false)
    end

    tail_x_phi = UInt128(ceil_div(S_t_big * BigInt(27), BigInt(4) << (-2 * E_min)))
    tail_x_lo = tail_x_phi + miss_grid

    env_0 = UInt128[v + miss_grid for v in F_env]
    env_2 = convolve_env_with_Dq(env_0, 2, d2_max, S_bits, M_sub, E_min, E_max, n_iv, tail_x_lo)
    env_3 = convolve_env_with_Dq(env_0, 3, d3_max, S_bits, M_sub, E_min, E_max, n_iv, tail_x_lo)
    env_23 = convolve_env_with_Dq(env_2, 3, d3_max, S_bits, M_sub, E_min, E_max, n_iv, tail_x_lo)

    r0_i = max(maximum(env_0), tail_x_lo)
    r2_i = max(maximum(env_2), tail_x_lo)
    r3_i = max(maximum(env_3), tail_x_lo)
    r23_i = max(maximum(env_23), tail_x_lo)

    rho_num = (
        w_part[1] * RB(BigInt(r0_i), S_t_big) +
        w_part[2] * RB(BigInt(r2_i), S_t_big) +
        w_part[3] * RB(BigInt(r3_i), S_t_big) +
        w_part[4] * RB(BigInt(r23_i), S_t_big)
    )
    rho_ub = rho_num // m3_p0
    if !(Z0 < rho_ub < Z1); fail("invalid rho_ub"); end
    return rho_ub, length(atoms), RB(BigInt(r0_i), S_t_big), RB(BigInt(r23_i), S_t_big)
end

# ---------------- Additional Excluded 31-Smooth Divisor Credit ----------------

function compute_smooth_credit(sc::Dict{String, Any}, params::Dict{String, Any}, primes_gt31::Vector{Int}, a_arr::Vector{Int}, b_arr::Vector{Int}, W_vec::Vector{RB}, dens::RB)
    K = Int(sc["K_parent"])
    L = Int64(sc["N_lim"])
    H_raw = params["smooth_credit_upper_H"]
    if !is_strict_int(H_raw) || BigInt(H_raw) < BigInt(10)^10 || BigInt(H_raw) > BigInt(10)^16
        fail("smooth_credit_upper_H must be in [10^10, 10^16]")
    end
    H = Int64(H_raw)
    P0 = Int[Int(x) for x in sc["P0"]]
    S_sm_big = BigInt(10)^32

    price = Vector{UInt128}(undef, length(W_vec))
    for t in eachindex(W_vec)
        val = W_vec[t] * dens
        p_int = div(numerator(val) * S_sm_big, denominator(val))
        if p_int <= 0; fail("non-positive scaled price"); end
        price[t] = UInt128(p_int)
    end

    p_cut = div(K, 16)
    order = Tuple{Int, Int, Int, Int}[]
    for idx in eachindex(primes_gt31)
        p = primes_gt31[idx]
        if p > p_cut; break; end
        a = a_arr[idx]; b = b_arr[idx]
        thr = Int(ceil_div(BigInt(2 * (p - 1)) * BigInt(a), BigInt(b)))
        push!(order, (thr, p, b, b - a))
    end
    sort!(order)

    cap = div(K - 1, 37)
    if !(Int64(cap) * Int64(cap) < L); fail("pairing threshold cap^2 < N_lim failed"); end

    tab = Vector{Vector{UInt128}}()
    push!(tab, zeros(UInt128, cap + 1)) # index d+1 holds divisor d
    for (thr, p, scale_b, den) in order
        while length(tab) <= thr
            push!(tab, copy(tab[end]))
        end
        row = tab[end]
        p2 = Int64(p) * Int64(p)
        d_lim = div(K - 1, p)
        sb = BigInt(scale_b)
        dn = BigInt(den) * BigInt(p2)
        for d in 1:d_lim
            num = BigInt(p + (Int64(d) * p2 < K ? 1 : 0)) * sb * S_sm_big
            row[d + 1] += UInt128(div(num, dn))
        end
    end

    end_thr = length(tab) - 1
    rows_cnt = Ref(0)
    gain_hi = Ref(UInt128(0))
    gain_lo = Ref(UInt128(0))

    function descend(upper::Int, n_val::Int64, supp::Int, tau::Int, divs::Vector{Int})
        if n_val > L
            row = tab[(tau <= end_thr ? tau : end_thr) + 1]
            s_d = UInt128(0)
            @inbounds for d in divs
                s_d += row[d + 1]
            end
            ph, pl = umul256(div(price[supp + 1], UInt128(n_val)), s_d)
            nh, nl = uadd256(gain_hi[], gain_lo[], ph, pl)
            gain_hi[] = nh; gain_lo[] = nl
            rows_cnt[] += 1
        end
        for i in 1:upper
            p = Int64(P0[i])
                if Int128(p) * Int128(n_val) > Int128(H); break; end
            x = p
            e = 1
            ds = divs
                while Int128(x) * Int128(n_val) <= Int128(H)
                if x <= cap
                    nds = copy(ds)
                    xi = Int(x)
                    @inbounds for d in divs
                        xd = xi * d
                        if xd <= cap; push!(nds, xd); end
                    end
                    ds = nds
                end
                descend(i - 1, n_val * x, supp | (1 << (i - 1)), tau * (e + 1), ds)
                e += 1
                if x > div(H, p); break; end
                x *= p
            end
        end
    end

    descend(length(P0), Int64(1), 0, 1, Int[1])
    gain = (BigInt(gain_hi[]) << 128) + BigInt(gain_lo[])
    return RB(gain, S_sm_big * S_sm_big), rows_cnt[]
end

# ---------------- Exact W(supp R_0)-Weighted Dual Q2/Q3 Peeling ----------------

function compute_peeling_costs(sc::Dict{String, Any}, params::Dict{String, Any}, primes_gt31::Vector{Int}, a_arr::Vector{Int}, b_arr::Vector{Int}, W_vec::Vector{RB}, u3_tail::RB)
    K_parent = Int(params["parent_cutoff_K"])
    if K_parent != Int(sc["K_parent"]); fail("parent_cutoff_K does not match pinned sonny_schedule K_parent"); end
    excl_min = Int(params["excluded_min_modulus"])
    deleted_smooth = Int[Int(x) for x in params["deleted_31_smooth_moduli"]]
    P0 = Int[Int(x) for x in sc["P0"]]
    U_bits = Int(params["perturb_scale_bits"])
    if U_bits < 32 || U_bits > 112; fail("perturb_scale_bits must be in [32, 112]"); end
    UNIT = BigInt(1) << U_bits

    prime_to_idx = Dict{Int, Int}()
    for idx in eachindex(primes_gt31)
        p = primes_gt31[idx]
        if p <= K_parent
            prime_to_idx[p] = idx
        else
            break
        end
    end

    smooth_found = Int[]
    targets = Dict{Int, Int}()
    for n in excl_min:(K_parent - 1)
        m = n
        for q in P0
            while m % q == 0; m = div(m, q); end
        end
        if m == 1
            push!(smooth_found, n)
        else
            tmp = m
            max_p = 1
            d = 37
            while d * d <= tmp
                while tmp % d == 0
                    max_p = d
                    tmp = div(tmp, d)
                end
                d += 2
            end
            if tmp > 1; max_p = tmp; end
            if !haskey(prime_to_idx, max_p); fail("largest prime factor not in schedule: " * string(max_p)); end
            if n % (max_p * max_p) == 0; fail("repeated largest prime factor in " * string(n)); end
            m_rem = div(n, max_p)
            if m_rem > 1 && div(m_rem, 2) * max_p >= excl_min
                fail("proper divisor not excluded for " * string(n))
            end
            targets[n] = max_p
        end
    end

    if smooth_found != deleted_smooth; fail("deleted_31_smooth_moduli mismatch"); end
    if length(targets) != Int(params["peeled_moduli_count"]); fail("peeled_moduli_count mismatch"); end
    if length(Set(values(targets))) != length(targets); fail("repeated largest prime stage across peeled moduli"); end

    target_primes = Set(values(targets))
    min_target_p = minimum(target_primes)

    u2_int = ceil_div(UNIT, BigInt(50000000))
    u3_int = ceil_div(numerator(u3_tail) * UNIT, denominator(u3_tail))
    U2_map = Dict{Int, RB}()
    U3_map = Dict{Int, RB}()
    for idx in length(primes_gt31):-1:1
        q = primes_gt31[idx]
        if q in target_primes
            U2_map[q] = RB(u2_int, UNIT)
            U3_map[q] = RB(u3_int, UNIT)
        end
        if q <= min_target_p; break; end
        a = BigInt(a_arr[idx]); b = BigInt(b_arr[idx]); qb = BigInt(q)
        qm1 = qb - BigInt(1)
        den2 = BigInt(4) * a * (b - a) * qm1 * qm1
        ext2 = b * b * UNIT + BigInt(4) * a * b * (BigInt(3) * qb - BigInt(1)) * u2_int
        u2_int += ceil_div(ext2, den2)

        qm1_3 = qm1 * qm1 * qm1
        den3 = BigInt(27) * a * a * (b - a) * qm1_3
        ext3 = BigInt(4) * b * b * b * UNIT + BigInt(27) * a * a * b * (BigInt(7) * qb * qb - BigInt(2) * qb + BigInt(1)) * u3_int
        u3_int += ceil_div(ext3, den3)
        if (idx & 0x3fff) == 0; GC.gc(false); end
    end

    costs = Dict{Int, RB}()
    for n in smooth_found
        costs[n] = RB(BigInt(1), BigInt(n))
    end

    n_p0 = length(P0)
    size_p0 = 1 << n_p0

    for n in sort!(collect(keys(targets)))
        p = targets[n]
        p_idx = prime_to_idx[p]
        a_p = a_arr[p_idx]; b_p = b_arr[p_idx]
        cp = rb_frac(b_p, b_p - a_p)
        m = div(n, p)

        full = cp // rb_int(n)
        m_tmp = m
        sh0 = zeros(Int, n_p0)
        for i in 1:n_p0
            q = P0[i]
            while m_tmp % q == 0
                m_tmp = div(m_tmp, q)
                sh0[i] += 1
            end
        end
        m1 = m_tmp
        m1_scan = m1
        for idx_r in 1:(p_idx - 1)
            r = primes_gt31[idx_r]
            if r > m1_scan; break; end
            if m1_scan % r == 0
                while m1_scan % r == 0; m1_scan = div(m1_scan, r); end
                xr = a_arr[idx_r]; yr = b_arr[idx_r]
                full *= rb_frac(yr, yr - xr)
            end
        end
        if m1_scan != 1; fail("m1 factorization mismatch for " * string(n)); end

        tau_m_proper = 0
        for d_i in 1:(m - 1)
            if m % d_i == 0; tau_m_proper += 1; end
        end
        cut = (rb_frac(a_p, b_p) + rb_frac(tau_m_proper, p)) * rb_int(p - 1)
        cap_hp = Int(fld(numerator(cut) - BigInt(1), denominator(cut)))

        pb = BigInt(p); pm1 = pb - BigInt(1)
        b2 = cp * U2_map[p] * (RB(BigInt(1), pb) + RB(BigInt(3) * pb - BigInt(1), pm1 * pm1))
        b3 = cp * U3_map[p] * (RB(BigInt(1), pb) + RB(BigInt(7) * pb * pb - BigInt(2) * pb + BigInt(1), pm1 * pm1 * pm1))

        h2_lim = Int(isqrt(fld(denominator(b2) - BigInt(1), numerator(b2))))
        k3_max = fld(denominator(b3) - BigInt(1), numerator(b3))
        lo3 = BigInt(0); hi3 = BigInt(h2_lim + 100)
        while (hi3 + BigInt(1))^3 <= k3_max; hi3 *= BigInt(2); end
        while lo3 < hi3
            mid3 = div(lo3 + hi3 + BigInt(1), BigInt(2))
            if mid3 * mid3 * mid3 <= k3_max; lo3 = mid3; else; hi3 = mid3 - BigInt(1); end
        end
        h3_lim = Int(lo3)
        cap = min(cap_hp, max(h2_lim, h3_lim))

        if U_bits > 112; fail("perturb_scale_bits exceeds UInt128 fast path"); end
        req = 0
        for i in 1:n_p0
            if sh0[i] > 0; req |= (1 << (i - 1)); end
        end
        EW_cond = Z0
        pmf = zeros(UInt128, cap + 1)
        sub = zeros(UInt128, cap + 1)
        ns = zeros(UInt128, cap + 1)
        for T in 0:(size_p0 - 1)
            if (T & req) != req; continue; end
            prT = Z1
            for i in 1:n_p0
                if sh0[i] > 0; continue; end
                q = P0[i]
                if ((T >> (i - 1)) & 1) != 0
                    prT *= rb_frac(1, q)
                else
                    prT *= rb_frac(q - 1, q)
                end
            end
            wT = prT * W_vec[T + 1]
            EW_cond += wT
            min_h = 1
            for i in 1:n_p0
                if sh0[i] > 0; min_h *= (sh0[i] + 1)
                elseif ((T >> (i - 1)) & 1) != 0; min_h *= 2
                end
            end
            if min_h > cap; continue; end
            wT_big = div(numerator(wT) * UNIT, denominator(wT))
            if wT_big == 0; continue; end
            fill!(sub, UInt128(0))
            sub[2] = UInt128(wT_big) # h_v = 1 at index 2
            max_h = 1
            for i in 1:n_p0
                if ((T >> (i - 1)) & 1) == 0; continue; end
                qu = UInt128(P0[i]); qm1_u = qu - UInt128(1)
                base_d = sh0[i] > 0 ? (sh0[i] + 1) : 2
                fill!(ns, UInt128(0))
                new_max = 0
                @inbounds for h_v in 1:max_h
                    v_i = sub[h_v + 1]
                    if v_i == 0; continue; end
                    num_v = v_i * qm1_u # <= 2^96 * 30 < 2^101 << 2^128
                    d_v = base_d
                    q_pow = qu
                    while h_v * d_v <= cap
                        inc = div(num_v, q_pow)
                        if inc == 0; break; end
                        hd = h_v * d_v
                        ns[hd + 1] += inc
                        if hd > new_max; new_max = hd; end
                        d_v += 1
                        if q_pow > div(num_v, qu); break; end
                        q_pow *= qu
                    end
                end
                sub, ns = ns, sub
                max_h = new_max
                if max_h == 0; break; end
            end
            @inbounds for h_v in 1:max_h
                v_i = sub[h_v + 1]
                if v_i != 0; pmf[h_v + 1] += v_i; end
            end
        end

        # Use zero-allocation dense UInt128 vector for U_bits <= 112 (here U_bits == 96)!
        after = zeros(UInt128, cap + 1)
        hi_sh = 128 - U_bits
        m1_rem = m1
        for idx_q in 1:(p_idx - 1)
            q = primes_gt31[idx_q]
            shift = 0
            while m1_rem % q == 0
                m1_rem = div(m1_rem, q)
                shift += 1
            end
            xq = shift == 0 ? BigInt(a_arr[idx_q]) : BigInt(0)
            yq = shift == 0 ? BigInt(b_arr[idx_q]) : BigInt(1)
            qb = BigInt(q)
            m0_w = UInt128(div(UNIT * (qb * (yq - xq) - yq), qb * (yq - xq)))
            mass = Tuple{Int, UInt128}[(shift + 1, m0_w)]
            den_q = (yq - xq) * qb
            g_idx = 1
            while true
                den_q *= qb
                w_g_big = div(UNIT * yq * (qb - BigInt(1)), den_q)
                if w_g_big == 0 || shift + 1 + g_idx > cap; break; end
                push!(mass, (shift + 1 + g_idx, UInt128(w_g_big)))
                g_idx += 1
            end
            fill!(after, UInt128(0))
            @inbounds for h_v in 1:cap
                v_i = pmf[h_v + 1]
                if v_i == 0; continue; end
                for (d_v, w_g) in mass
                    hd = h_v * d_v
                    if hd > cap; break; end
                    ph, pl = umul256(v_i, w_g)
                    inc = (ph << hi_sh) | (pl >> U_bits)
                    if inc == 0; break; end
                    after[hd + 1] += inc
                end
            end
            pmf, after = after, pmf
        end
        if m1_rem != 1; fail("bad conditioning remainder for " * string(n)); end
        pmf_sum = BigInt(0)
        @inbounds for h_v in 1:cap
            if pmf[h_v + 1] != 0; pmf_sum += BigInt(pmf[h_v + 1]); end
        end
        if pmf_sum > ceil_div(numerator(EW_cond) * UNIT, denominator(EW_cond))
            fail("pmf mass exceeded conditional W expectation")
        end

        sav = Z0
        @inbounds for h_v in 1:cap
            v_u = pmf[h_v + 1]
            if v_u == 0; continue; end
            hb = BigInt(h_v)
            t2 = rb_int(hb * hb) * b2
            t3 = rb_int(hb * hb * hb) * b3
            pen = t2 < t3 ? t2 : t3
            if pen < Z1
                sav += RB(BigInt(v_u), UNIT) * (Z1 - pen)
            end
        end
        if sav > EW_cond; fail("saving exceeded EW_cond"); end
        costs[n] = full * (EW_cond - sav)
        GC.gc(false)
    end

    return costs, length(targets)
end

# ---------------- Main Certificate Replay ----------------

function verify_certificate_obj(data, full_run::Bool=true)
    if !(data isa Dict); fail("root JSON must be object"); end
    req_top = Set([
        "schema_version", "world_record_id", "constant_id", "bound_type",
        "unconditional", "sota_reference", "upstream_bridge", "parameters",
        "sonny_schedule",
    ])
    if Set(keys(data)) != req_top; fail("top-level schema keys mismatch"); end
    if data["schema_version"] != EXPECTED_SCHEMA; fail("schema_version mismatch"); end
    if data["world_record_id"] != "WR90"; fail("world_record_id mismatch"); end
    if data["constant_id"] != "C_90a"; fail("constant_id mismatch"); end
    if data["bound_type"] != "upper"; fail("bound_type mismatch"); end
    if data["unconditional"] !== false; fail("unconditional must be false for bridged C_90a certificate"); end

    sota_sha = sha256_str(canon_json(data["sota_reference"]))
    if sota_sha != EXPECTED_SOTA_SHA256; fail("sota_reference SHA-256 mismatch"); end
    bridge_sha = sha256_str(canon_json(data["upstream_bridge"]))
    if bridge_sha != EXPECTED_BRIDGE_SHA256; fail("upstream_bridge SHA-256 mismatch"); end
    sched_sha = sha256_str(canon_json(data["sonny_schedule"]))
    if sched_sha != EXPECTED_SCHEDULE_SHA256; fail("sonny_schedule SHA-256 mismatch"); end

    params = data["parameters"]
    sc = data["sonny_schedule"]
    if !(params isa Dict) || !(sc isa Dict); fail("parameters and sonny_schedule must be objects"); end
    req_params = Set([
        "target_upper_bound", "excluded_min_modulus", "parent_cutoff_K",
        "deleted_31_smooth_moduli", "peeled_moduli_count", "smooth_credit_upper_H",
        "tilt_scale_bits", "tilt_mid_split_prime", "tilt_A_max_hi", "tilt_A_max",
        "tilt_B_max", "tilt_octave_subdivisions", "tilt_E_min", "tilt_E_max",
        "tilt_d2_max", "tilt_d3_max", "perturb_scale_bits",
    ])
    if Set(keys(params)) != req_params; fail("parameters schema keys mismatch"); end

    K_parent_raw = get(sc, "K_parent", nothing)
    parent_cutoff_raw = get(params, "parent_cutoff_K", nothing)
    if !is_strict_int(K_parent_raw) || !is_strict_int(parent_cutoff_raw) || parent_cutoff_raw != K_parent_raw
        fail("parent_cutoff_K does not match pinned sonny_schedule K_parent")
    end
    tilt_bits_raw = get(params, "tilt_scale_bits", nothing)
    perturb_bits_raw = get(params, "perturb_scale_bits", nothing)
    smooth_H_raw = get(params, "smooth_credit_upper_H", nothing)
    if !is_strict_int(tilt_bits_raw) || !(BigInt(32) <= tilt_bits_raw <= BigInt(62)); fail("tilt_scale_bits must be in [32, 62]"); end
    if !is_strict_int(perturb_bits_raw) || !(BigInt(32) <= perturb_bits_raw <= BigInt(112)); fail("perturb_scale_bits must be in [32, 112]"); end
    if !is_strict_int(smooth_H_raw) || !(BigInt(10)^10 <= BigInt(smooth_H_raw) <= BigInt(10)^16)
        fail("smooth_credit_upper_H must be in [10^10, 10^16]")
    end
    support_raw = (
        get(params, "tilt_mid_split_prime", nothing),
        get(params, "tilt_A_max_hi", nothing),
        get(params, "tilt_A_max", nothing),
        get(params, "tilt_B_max", nothing),
        get(params, "tilt_octave_subdivisions", nothing),
        get(params, "tilt_E_min", nothing),
        get(params, "tilt_E_max", nothing),
        get(params, "tilt_d2_max", nothing),
        get(params, "tilt_d3_max", nothing),
    )
    if !all(is_strict_int, support_raw); fail("tilted averaging support parameters must be integers"); end
    if !(BigInt(37) <= support_raw[1] <= BigInt(10)^7 && BigInt(0) <= support_raw[3] <= BigInt(64) && BigInt(0) <= support_raw[2] <= support_raw[3] && BigInt(0) <= support_raw[4] <= BigInt(32) && BigInt(1) <= support_raw[5] <= BigInt(1024) && BigInt(-64) <= support_raw[6] <= BigInt(-1) && BigInt(0) <= support_raw[7] <= BigInt(128) && BigInt(1) <= support_raw[8] <= BigInt(64) && BigInt(1) <= support_raw[9] <= BigInt(64))
        fail("tilted averaging support parameters out of range")
    end
    tilt_A_max = Int(support_raw[3]); tilt_B_max = Int(support_raw[4]); tilt_E_max = Int(support_raw[7]); tilt_d2_max = Int(support_raw[8]); tilt_d3_max = Int(support_raw[9])
    if (BigInt(1) << tilt_A_max) * (BigInt(3)^tilt_B_max) * BigInt(tilt_d2_max) * BigInt(tilt_d3_max) >= (BigInt(1) << tilt_E_max)
        fail("E_max too small to cover full tilted averaging support")
    end
    del_sm = get(params, "deleted_31_smooth_moduli", nothing)
    peel_cnt = get(params, "peeled_moduli_count", nothing)
    if !(del_sm isa Vector) || !all(x -> is_strict_int(x) && BigInt(1) <= x < K_parent_raw, del_sm)
        fail("deleted_31_smooth_moduli must be list of integers in [1, K_parent - 1]")
    end
    if !is_strict_int(peel_cnt) || !(BigInt(0) <= peel_cnt <= K_parent_raw)
        fail("peeled_moduli_count out of range")
    end

    target_ub_raw = get(params, "target_upper_bound", nothing)
    excl_min_raw = get(params, "excluded_min_modulus", nothing)
    if !(is_strict_int(target_ub_raw) && is_strict_int(excl_min_raw) && excl_min_raw == target_ub_raw + 1)
        fail("target_upper_bound / excluded_min_modulus mismatch")
    end
    if !(1 <= target_ub_raw < K_parent_raw); fail("target_upper_bound must satisfy 1 <= target_upper_bound < K_parent"); end
    target_ub = Int(target_ub_raw)
    excl_min = Int(excl_min_raw)
    live_main = Int(data["sota_reference"]["live_main_bound"])
    live_pr = Int(data["sota_reference"]["live_open_pr_bound"])
    if !(target_ub < live_pr < live_main)
        fail("target bound does not strictly beat BOTH live main and live open PR #1143")
    end

    d_tail, k_c, u3_tail = verify_dusart_and_tail_domain(sc)
    P0 = Int[Int(x) for x in sc["P0"]]
    Q_val, W_vec, law, dens = compute_shearer_exact(Int(sc["K_parent"]), P0)
    I0_exact = Z1 - Q_val

    mp = sc["mpfr_dyadic_256"]
    ar = sc["arb_dyadic_256"]
    D256 = BigInt(1) << 256
    I0_mp = RB(parse_pos_int_str(mp["I0_hi"], "I0_hi"), D256)
    L_fin_mp = RB(parse_pos_int_str(mp["L_fin_hi"], "L_fin_hi"), D256)
    L_mid_mp = RB(parse_pos_int_str(mp["L_mid_hi"], "L_mid_hi"), D256)
    L_tail_mp = RB(parse_pos_int_str(mp["L_tail_hi"], "L_tail_hi"), D256)
    G_mp = RB(parse_pos_int_str(mp["G_p_lo"], "G_p_lo"), D256)
    Lam_mp = RB(parse_pos_int_str(mp["Lambda_lo"], "Lambda_lo"), D256)
    R_mp = RB(parse_pos_int_str(mp["R_thm3_lo"], "R_thm3_lo"), D256)
    U_tot_mp = RB(parse_pos_int_str(mp["U_tot_hi"], "U_tot_hi"), D256)

    if !(I0_exact <= I0_mp); fail("exact I0 exceeds MPFR I0_hi"); end
    U_mp = I0_mp + L_fin_mp + L_mid_mp + L_tail_mp - G_mp - Lam_mp - R_mp
    if !(U_mp <= U_tot_mp < Z1); fail("MPFR parent sum invalid"); end

    L_fin_ar = RB(parse_pos_int_str(ar["L_fin_hi"], "arb L_fin_hi"), D256)
    L_mid_ar = RB(parse_pos_int_str(ar["L_mid_hi"], "arb L_mid_hi"), D256)
    L_tail_ar = RB(parse_pos_int_str(ar["L_tail_hi"], "arb L_tail_hi"), D256)
    G_ar = RB(parse_pos_int_str(ar["G_p_lo"], "arb G_p_lo"), D256)
    Lam_ar = RB(parse_pos_int_str(ar["Lambda_lo"], "arb Lambda_lo"), D256)
    R_ar = RB(parse_pos_int_str(ar["R_thm3_lo"], "arb R_thm3_lo"), D256)
    U_ar = I0_exact + L_fin_ar + L_mid_ar + L_tail_ar - G_ar - Lam_ar - R_ar
    if !(U_ar < Z1); fail("Arb parent sum invalid"); end

    if !full_run
        return nothing
    end

    all_primes = sieve_primes_up_to(Int(sc["P_1"]))
    primes_gt31, a_arr, b_arr = build_schedule(sc, all_primes)

    T3_ub, m3_p0, w_part = compute_cubic_majorant(sc, primes_gt31, a_arr, b_arr, law)
    if !(T3_ub <= L_tail_mp); fail("MPFR L_tail_hi below exact cubic majorant T_3"); end
    if !(T3_ub <= L_tail_ar); fail("Arb L_tail_hi below exact cubic majorant T_3"); end

    rho_ub, n_atoms, r0_ub, r23_ub = compute_exact_tilted_rho(params, primes_gt31, a_arr, b_arr, m3_p0, w_part)
    smooth_gain_lo, smooth_rows = compute_smooth_credit(sc, params, primes_gt31, a_arr, b_arr, W_vec, dens)
    costs, n_peeled = compute_peeling_costs(sc, params, primes_gt31, a_arr, b_arr, W_vec, u3_tail)
    total_cost_ub = Z0
    for v in values(costs); total_cost_ub += v; end

    final_mpfr_ub = U_mp - L_tail_mp * (Z1 - rho_ub) - smooth_gain_lo + total_cost_ub
    final_arb_ub = U_ar - L_tail_ar * (Z1 - rho_ub) - smooth_gain_lo + total_cost_ub
    margin_mpfr_lo = Z1 - final_mpfr_ub
    margin_arb_lo = Z1 - final_arb_ub

    if !(final_mpfr_ub < Z1 && margin_mpfr_lo > Z0); fail("MPFR final contradiction failed"); end
    if !(final_arb_ub < Z1 && margin_arb_lo > Z0); fail("Arb final contradiction failed"); end

    return (
        target_ub = target_ub, excl_min = excl_min, live_main = live_main, live_pr = live_pr,
        sota_sha = sota_sha, bridge_sha = bridge_sha, sched_sha = sched_sha,
        T3_ub = T3_ub, rho_ub = rho_ub, r0_ub = r0_ub, r23_ub = r23_ub, n_atoms = n_atoms,
        smooth_gain_lo = smooth_gain_lo, smooth_rows = smooth_rows,
        n_peeled = n_peeled, total_cost_ub = total_cost_ub, cost_13081_ub = costs[13081],
        final_mpfr_ub = final_mpfr_ub, final_arb_ub = final_arb_ub,
        margin_mpfr_lo = margin_mpfr_lo, margin_arb_lo = margin_arb_lo,
        primes_gt31 = primes_gt31, a_arr = a_arr, b_arr = b_arr, W_vec = W_vec, u3_tail = u3_tail,
    )
end

function run_negative_controls(data, ctx)
    function expect_reject(tag::String, fn)
        try
            fn()
        catch e
            if e isa VerificationError; return; end
            rethrow(e)
        end
        fail("negative control FAILED to reject: " * tag)
    end

    m1 = deepcopy(data); m1["schema_version"] = "wrong"
    expect_reject("schema_mismatch", () -> verify_certificate_obj(m1, false))

    m2 = deepcopy(data); m2["world_record_id"] = "WR89"
    expect_reject("wr_id_mismatch", () -> verify_certificate_obj(m2, false))

    m3 = deepcopy(data); m3["constant_id"] = "C_90b"
    expect_reject("const_id_mismatch", () -> verify_certificate_obj(m3, false))

    m4 = deepcopy(data); m4["unconditional"] = true
    expect_reject("unconditional_spoof", () -> verify_certificate_obj(m4, false))

    m5 = deepcopy(data); m5["sota_reference"]["live_open_pr_bound"] = BigInt(13080)
    expect_reject("sota_tamper", () -> verify_certificate_obj(m5, false))

    m6 = deepcopy(data); m6["upstream_bridge"]["license_audit"] = "tampered"
    expect_reject("bridge_tamper", () -> verify_certificate_obj(m6, false))

    m7 = deepcopy(data); m7["sonny_schedule"]["deltas_num"][1] = m7["sonny_schedule"]["deltas_num"][1] + BigInt(1)
    expect_reject("schedule_tamper", () -> verify_certificate_obj(m7, false))

    m8 = deepcopy(data); m8["parameters"]["target_upper_bound"] = BigInt(13081); m8["parameters"]["excluded_min_modulus"] = BigInt(13082)
    expect_reject("target_ties_pr", () -> verify_certificate_obj(m8, false))

    m9 = deepcopy(data); m9["parameters"]["excluded_min_modulus"] = BigInt(13082)
    expect_reject("excl_min_mismatch", () -> verify_certificate_obj(m9, false))

    m9b = deepcopy(data)
    m9b["parameters"]["parent_cutoff_K"] = BigInt(13091)
    m9b["parameters"]["target_upper_bound"] = BigInt(13078)
    m9b["parameters"]["excluded_min_modulus"] = BigInt(13079)
    m9b["parameters"]["peeled_moduli_count"] = BigInt(11)
    expect_reject("parent_cutoff_unpinned", () -> verify_certificate_obj(m9b, false))

    m9c = deepcopy(data); m9c["parameters"]["tilt_scale_bits"] = BigInt(65)
    expect_reject("tilt_scale_bits_overflow", () -> verify_certificate_obj(m9c, false))

    sc10 = deepcopy(data["sonny_schedule"]); sc10["delta_tail_num"] = BigInt(800)
    expect_reject("dusart_tail_fail", () -> verify_dusart_and_tail_domain(sc10))

    sc11 = deepcopy(data["sonny_schedule"]); sc11["pi_P1"] = BigInt(664578)
    expect_reject("dusart_pi_wrong", () -> verify_dusart_and_tail_domain(sc11))

    P0 = Int[Int(x) for x in data["sonny_schedule"]["P0"]]
    expect_reject("shearer_small_K", () -> compute_shearer_exact(100, P0))

    sc13 = deepcopy(data["sonny_schedule"]); sc13["deltas_num"][1] = BigInt(999999)
    expect_reject("invalid_distortion", () -> build_schedule(sc13, vcat(P0, ctx.primes_gt31)))

    l_tail_mp = RB(parse_pos_int_str(data["sonny_schedule"]["mpfr_dyadic_256"]["L_tail_hi"], "L_tail_hi"), BigInt(1) << 256)
    expect_reject("L_tail_below_T3", () -> (ctx.T3_ub > l_tail_mp * rb_frac(999999999, 1000000000) ? fail("T3") : nothing))

    p15 = deepcopy(data["parameters"]); p15["tilt_E_max"] = BigInt(60)
    expect_reject("tilt_E_max_too_small", () -> compute_exact_tilted_rho(p15, ctx.primes_gt31[1:200], ctx.a_arr[1:200], ctx.b_arr[1:200], Z1, RB[Z1, Z0, Z0, Z0]))

    p16 = deepcopy(data["parameters"]); p16["deleted_31_smooth_moduli"] = Any[]
    expect_reject("peel_missing_13090", () -> compute_peeling_costs(data["sonny_schedule"], p16, ctx.primes_gt31, ctx.a_arr, ctx.b_arr, ctx.W_vec, ctx.u3_tail))

    p17 = deepcopy(data["parameters"]); p17["peeled_moduli_count"] = BigInt(17)
    expect_reject("peel_count_wrong", () -> compute_peeling_costs(data["sonny_schedule"], p17, ctx.primes_gt31, ctx.a_arr, ctx.b_arr, ctx.W_vec, ctx.u3_tail))

    p18 = deepcopy(data["parameters"]); p18["excluded_min_modulus"] = BigInt(13000); p18["peeled_moduli_count"] = BigInt(99)
    expect_reject("peel_repeated_prime", () -> compute_peeling_costs(data["sonny_schedule"], p18, ctx.primes_gt31, ctx.a_arr, ctx.b_arr, ctx.W_vec, ctx.u3_tail))

    expect_reject("drop_smooth_credit", () -> (ctx.final_mpfr_ub + ctx.smooth_gain_lo >= Z1 ? fail("no_contradiction") : nothing))

    l_tail_ar = RB(parse_pos_int_str(data["sonny_schedule"]["arb_dyadic_256"]["L_tail_hi"], "arb L_tail_hi"), BigInt(1) << 256)
    expect_reject("drop_cubic_tilt", () -> (ctx.final_arb_ub + l_tail_ar * (Z1 - ctx.rho_ub) >= Z1 ? fail("no_contradiction") : nothing))

    expect_reject("json_float_reject", () -> parse_strict_json(Vector{UInt8}(codeunits("{\"x\": 0.157}"))))
    expect_reject("json_dup_key_reject", () -> parse_strict_json(Vector{UInt8}(codeunits("{\"a\": 1, \"a\": 2}"))))

    return 24
end

function main()::Int
    if length(ARGS) != 1
        println("REJECTED: usage: verify_c90a_ub_engine2.jl <cert.json>")
        return 1
    end
    raw = UInt8[]
    try
        raw = read(ARGS[1])
    catch e
        println("REJECTED: cannot read certificate: " * string(e))
        return 1
    end
    try
        sha256_self_test()
        cert_sha = sha256_bytes(raw)
        data = parse_strict_json(raw)
        ctx = verify_certificate_obj(data, true)
        n_nc = run_negative_controls(data, ctx)
        println("STATUS: VERIFIED")
        println("WORLD_RECORD: WR90")
        println("CONSTANT: C_90a (upper, unconditional=false, MIT+Apache-2.0 bridge)")
        println("CERT_SHA256: " * cert_sha)
        println("SOTA_SHA256: " * ctx.sota_sha)
        println("BRIDGE_SHA256: " * ctx.bridge_sha)
        println("SCHEDULE_SHA256: " * ctx.sched_sha)
        println("CERTIFIED_BOUND: C_90a <= " * string(ctx.target_ub) * " (excludes min modulus >= " * string(ctx.excl_min) * ")")
        println("LIVE_SOTA_COMPARISON: beats main (" * string(ctx.live_main) * ") by " * string(ctx.live_main - ctx.target_ub) * " and open PR #1143 (" * string(ctx.live_pr) * ") by " * string(ctx.live_pr - ctx.target_ub))
        println("TILT_2D_D2D3_RHO_UB: <= " * fmt_fixed12_ceil(ctx.rho_ub) * " (atoms=" * string(ctx.n_atoms) * " r0<=" * fmt_fixed12_ceil(ctx.r0_ub) * " r23<=" * fmt_fixed12_ceil(ctx.r23_ub) * ")")
        println("SMOOTH_CREDIT_LO: >= " * fmt_fixed12_floor(ctx.smooth_gain_lo) * " (rows=" * string(ctx.smooth_rows) * ")")
        println("PEELING_COST_UB: <= " * fmt_fixed12_ceil(ctx.total_cost_ub) * " (peeled=" * string(ctx.n_peeled) * "+13090 cost_13081<=" * fmt_fixed12_ceil(ctx.cost_13081_ub) * ")")
        println("FINAL_MPFR_UB: <= " * fmt_fixed12_ceil(ctx.final_mpfr_ub) * " (margin >= " * fmt_fixed12_floor(ctx.margin_mpfr_lo) * ")")
        println("FINAL_ARB_UB: <= " * fmt_fixed12_ceil(ctx.final_arb_ub) * " (margin >= " * fmt_fixed12_floor(ctx.margin_arb_lo) * ")")
        println("BUILTIN_NEGATIVE_CONTROLS: " * string(n_nc) * "/" * string(n_nc) * " REJECTED")
        return 0
    catch e
        if e isa VerificationError
            println("REJECTED: " * e.msg)
            return 1
        end
        println("REJECTED: unexpected error: " * string(typeof(e)))
        return 1
    end
end

exit(main())
