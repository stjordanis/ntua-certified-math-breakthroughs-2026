# Pure Base Julia 1.12.7 Engine 2 Independent Verifier for WR #88 (C_95a UB)
# Zero using/import, zero @assert, zero floats, NIST FIPS 180-4 SHA-256 (20/20 self-tests),
# strict RFC-8259 zero-float JSON parser, canonical SHA-256 pinning for sota_reference,
# upstream_bridge, and lra_margin_blocks, exact Rational{BigInt} replay, 99 descent FM,
# 36 antipode FM, 45x2 = 90 QF_LRA margin FM proofs, and 24 built-in negative controls.

const EXPECTED_SCHEMA = "wr88_c95a_ub_v1"
const EXPECTED_SOTA_SHA256 = "204f0a68b7ed3ae8842bc0ecd5ba8bf41a8fa515de20e74543366c909d0be7a8"
const EXPECTED_BRIDGE_SHA256 = "6c6dd9d69abb33569be67ba0980ad2f260a07849afd5e7425c29d9671b1832f0"
const EXPECTED_LRA_SHA256 = "928cca93743d5416acb34efdc53956a866a3d9f6ed33416756a6745d46e9bd3d"

const RB = Rational{BigInt}
const Z0 = RB(BigInt(0), BigInt(1))
const Z1 = RB(BigInt(1), BigInt(1))
const ZM1 = RB(BigInt(-1), BigInt(1))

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
        pos += 1
        out = IOBuffer()
        while pos <= n
            b = raw[pos]
            if b == 0x22
                pos += 1
                return String(take!(out))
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
                else
                    fail("invalid escape sequence")
                end
            elseif b < 0x20
                fail("unescaped control character in string")
            else
                write(out, b); pos += 1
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
        if b == 0x22
            return parse_str()
        elseif b == 0x7b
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
        elseif b == 0x5b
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
        elseif b == 0x74
            if pos + 3 <= n && raw[pos:(pos + 3)] == UInt8['t', 'r', 'u', 'e']; pos += 4; return true; end
            fail("invalid literal")
        elseif b == 0x66
            if pos + 4 <= n && raw[pos:(pos + 4)] == UInt8['f', 'a', 'l', 's', 'e']; pos += 5; return false; end
            fail("invalid literal")
        elseif b == 0x6e
            if pos + 3 <= n && raw[pos:(pos + 3)] == UInt8['n', 'u', 'l', 'l']; pos += 4; return nothing; end
            fail("invalid literal")
        elseif b == 0x2d || (0x30 <= b <= 0x39)
            return parse_int()
        else
            fail("unexpected character in JSON")
        end
    end
    val = parse_val(0)
    skip_ws()
    if pos != n + 1; fail("trailing garbage in JSON"); end
    return val
end

function canon_json_str(s::String)::String
    io = IOBuffer()
    write(io, '"')
    hex = "0123456789abcdef"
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
            write(io, hex[((o >> 12) & 0x0f) + 1])
            write(io, hex[((o >> 8) & 0x0f) + 1])
            write(io, hex[((o >> 4) & 0x0f) + 1])
            write(io, hex[(o & 0x0f) + 1])
        else
            write(io, ch)
        end
    end
    write(io, '"')
    return String(take!(io))
end

function canon_json(v)::String
    if v === nothing
        return "null"
    elseif v isa Bool
        return v ? "true" : "false"
    elseif v isa Integer
        return string(v)
    elseif v isa String
        return canon_json_str(v)
    elseif v isa Vector
        io = IOBuffer()
        write(io, '[')
        for i in eachindex(v)
            if i > 1; write(io, ','); end
            write(io, canon_json(v[i]))
        end
        write(io, ']')
        return String(take!(io))
    elseif v isa Dict
        ks = sort!(collect(keys(v)))
        io = IOBuffer()
        write(io, '{')
        for i in eachindex(ks)
            if i > 1; write(io, ','); end
            write(io, canon_json_str(ks[i]))
            write(io, ':')
            write(io, canon_json(v[ks[i]]))
        end
        write(io, '}')
        return String(take!(io))
    else
        fail("unsupported canonical JSON type")
    end
end

# ---------------- Exact Rational Helpers ----------------

is_strict_int(x) = (x isa BigInt) || (x isa Int)

function is_all_digits(s::AbstractString)::Bool
    if isempty(s); return false; end
    for c in s
        if c < '0' || c > '9'; return false; end
    end
    return true
end

function parse_exact_rat(s, label::String)::RB
    if !(s isa String) || isempty(s); fail("expected rational string for " * label); end
    if occursin('.', s) || occursin('e', s) || occursin('E', s) || occursin(' ', s)
        fail("malformed rational string for " * label)
    end
    if occursin('/', s)
        parts = split(s, '/')
        if length(parts) != 2; fail("invalid fraction syntax for " * label); end
        a_s = String(parts[1]); b_s = String(parts[2])
        if isempty(a_s) || isempty(b_s); fail("empty numerator/denominator for " * label); end
        if a_s[1] == '-'
            if length(a_s) == 1 || !is_all_digits(SubString(a_s, 2)); fail("invalid numerator for " * label); end
        elseif !is_all_digits(a_s)
            fail("invalid numerator for " * label)
        end
        if !is_all_digits(b_s); fail("invalid denominator for " * label); end
        den = parse(BigInt, b_s)
        if den <= 0; fail("non-positive denominator for " * label); end
        return RB(parse(BigInt, a_s), den)
    end
    if s[1] == '-'
        if length(s) == 1 || !is_all_digits(SubString(s, 2)); fail("invalid integer rational for " * label); end
    elseif !is_all_digits(s)
        fail("invalid integer rational for " * label)
    end
    return RB(parse(BigInt, s), BigInt(1))
end

function frac_str(x::RB)::String
    d = denominator(x)
    n = numerator(x)
    return d == 1 ? string(n) : (string(n) * "/" * string(d))
end

rb_int(k::Integer)::RB = RB(BigInt(k), BigInt(1))
rb_frac(a::Integer, b::Integer)::RB = RB(BigInt(a), BigInt(b))

# ---------------- Exact Rational Fourier-Motzkin Engine ----------------

const FMRow = Tuple{Vector{RB}, RB, Bool}

function fm_rows_unsat(rows_in::Vector{FMRow})::Bool
    rows = rows_in
    while true
        reduced = Dict{Vector{RB}, Tuple{RB, Bool}}()
        for (coeff, bound, strict) in rows
            scale = Z0
            found = false
            for c in coeff
                if c != Z0
                    scale = c < Z0 ? -c : c
                    found = true
                    break
                end
            end
            if !found
                if bound < Z0 || (strict && bound == Z0)
                    return true
                end
                continue
            end
            key = Vector{RB}(undef, length(coeff))
            for i in eachindex(coeff)
                key[i] = coeff[i] // scale
            end
            val = (bound // scale, !strict) # false (strict) < true (weak)
            if !haskey(reduced, key)
                reduced[key] = val
            else
                old = reduced[key]
                if val[1] < old[1] || (val[1] == old[1] && !val[2] && old[2])
                    reduced[key] = val
                end
            end
        end
        if isempty(reduced)
            return false
        end
        ncols = length(first(keys(reduced)))
        # Exact equality elimination
        eq_done = false
        for (key, (b1, w1)) in reduced
            nkey = Vector{RB}(undef, ncols)
            for i in 1:ncols; nkey[i] = -key[i]; end
            if haskey(reduced, nkey)
                b2, w2 = reduced[nkey]
                s = b1 + b2
                if s < Z0 || (s == Z0 && !(w1 && w2))
                    return true
                end
                if s == Z0
                    piv_j = 0
                    for idx in 1:ncols
                        if key[idx] != Z0; piv_j = idx; break; end
                    end
                    piv = key[piv_j]
                    nrows = FMRow[]
                    for (coeff, (bd, wk)) in reduced
                        cj = coeff[piv_j]
                        nc = Vector{RB}(undef, ncols - 1)
                        if cj == Z0
                            k = 1
                            for i in 1:ncols
                                if i != piv_j; nc[k] = coeff[i]; k += 1; end
                            end
                            push!(nrows, (nc, bd, !wk))
                        else
                            fac = cj // piv
                            k = 1
                            for i in 1:ncols
                                if i != piv_j; nc[k] = coeff[i] - fac * key[i]; k += 1; end
                            end
                            push!(nrows, (nc, bd - fac * b1, !wk))
                        end
                    end
                    rows = nrows
                    eq_done = true
                    break
                end
            end
        end
        if eq_done; continue; end
        best_j = 1
        best_cost = typemax(Int)
        for j in 1:ncols
            p = 0; m = 0
            for k in keys(reduced)
                if k[j] > Z0; p += 1
                elseif k[j] < Z0; m += 1
                end
            end
            cost = p * m
            if cost < best_cost
                best_cost = cost
                best_j = j
                if cost == 0; break; end
            end
        end
        pos = Tuple{RB, Vector{RB}, RB, Bool}[]
        neg = Tuple{RB, Vector{RB}, RB, Bool}[]
        nrows = FMRow[]
        for (coeff, (bd, wk)) in reduced
            head = coeff[best_j]
            tail = Vector{RB}(undef, ncols - 1)
            k = 1
            for i in 1:ncols
                if i != best_j; tail[k] = coeff[i]; k += 1; end
            end
            if head == Z0
                push!(nrows, (tail, bd, !wk))
            elseif head > Z0
                push!(pos, (head, tail, bd, wk))
            else
                push!(neg, (-head, tail, bd, wk))
            end
        end
        for (a, x, p_bd, w) in pos
            for (b, y, q_bd, v) in neg
                nc = Vector{RB}(undef, length(x))
                for i in eachindex(x)
                    nc[i] = b * x[i] + a * y[i]
                end
                push!(nrows, (nc, b * p_bd + a * q_bd, !(w && v)))
            end
        end
        rows = nrows
    end
end

function verify_descent_fm(H::RB, M::RB, short::RB, long_thr::RB)::Int
    retained_margin = rb_frac(41, 10)
    count = 0
    for mode in 0:3
        for j in -3:3
            for sgn in (-1, 1)
                for large in (false, true)
                    if j == sgn * (large ? 1 : 0) - (sgn < 0 ? 1 : 0)
                        continue
                    end
                    delta = mode == 0 ? Z0 : (mode == 1 ? -short : long_thr)
                    lo = mode == 0 ? Z0 : (mode == 1 ? -short : (mode == 2 ? retained_margin : -retained_margin))
                    margin = mode == 0 ? Z0 : (mode == 1 ? -short : (mode == 2 ? retained_margin : Z0))
                    rows = FMRow[
                        (RB[Z0, ZM1], -H - rb_int(mode == 1 ? 9 : 0), mode == 1),
                        (RB[ZM1, Z0], -lo, mode != 3),
                        (RB[Z1, ZM1], -margin, true),
                        (RB[rb_int(-sgn), rb_int(-sgn * j)], -M, true),
                        (RB[rb_int(sgn), rb_int(sgn * j)], 2 * H - M, true),
                    ]
                    if mode == 3
                        push!(rows, (RB[Z1, Z0], Z0, true))
                        if j != -1; continue; end
                    end
                    if large
                        push!(rows, (RB[rb_int(-sgn), rb_int(1 - sgn * j)], -delta, true))
                    else
                        push!(rows, (RB[rb_int(sgn), rb_int(sgn * j - 1)], delta, false))
                    end
                    if mode == 1
                        opts = sgn == 1 ?
                            FMRow[(RB[Z1, ZM1], -short, true), (RB[Z1, rb_int(j)], H, false)] :
                            FMRow[(RB[ZM1, Z0], -short, true), (RB[ZM1, rb_int(-j)], H, false)]
                        for opt in opts
                            if !fm_rows_unsat(vcat(rows, FMRow[opt]))
                                fail("descent FM failed")
                            end
                            count += 1
                        end
                    else
                        if !fm_rows_unsat(rows)
                            fail("descent FM failed")
                        end
                        count += 1
                    end
                end
            end
        end
    end
    return count
end

function verify_antipodes_fm(Q::RB)::Int
    H = 2 * Q
    gamma = Q - rb_int(21)
    count = 0
    for ci in 0:2, cj in 0:2, chi in 0:1, side in (-1, 1)
        m = ci - cj - 2 * (1 - chi)
        sg = 2 * chi - 1
        h = rb_frac(side < 0 ? 319 : 299, 10)
        rows = FMRow[
            (RB[Z0, Z0, Z0, Z0, Z1], rb_int(side < 0 ? 20 : 18), false),
            (RB[Z0, Z0, Z0, Z0, ZM1], Z0, false),
            (RB[Z0, Z0, Z1, ZM1, ZM1], H, false),
            (RB[Z0, Z0, ZM1, Z1, ZM1], H, false),
            (RB[Z0, Z0, ZM1, Z1, rb_int(-m)], rb_int(m) * H - Q + rb_int(8), false),
            (RB[Z0, Z0, Z1, ZM1, rb_int(m - 1)], Q + rb_int(8) - rb_int(m) * H, false),
            (RB[rb_int(sg), rb_int(-sg), Z0, Z0, Z0], rb_int(6) - Q, true),
            (RB[rb_int(-sg), rb_int(sg), Z0, Z0, Z0], rb_int(4) * Q - gamma, true),
        ]
        for (idx, cnt) in ((1, ci), (2, cj))
            for sgn in (1, -1)
                r = RB[Z0, Z0, Z0, Z0, Z0]
                r[idx] = rb_int(sgn)
                push!(rows, (r, H, false))
            end
            for low in (0, 1)
                sgn = (cnt + low >= 2) ? -1 : 1
                r = RB[Z0, Z0, Z0, Z0, Z0]
                r[idx] = rb_int(sgn)
                r[idx + 2] = rb_int(-sgn)
                r[5] = rb_int(sgn * low * side)
                push!(rows, (r, -h - rb_int(sgn * low) * H, true))
            end
        end
        if ci == 0 && cj == 0
            push!(rows, (RB[Z0, Z1, Z0, Z0, Z0], -Q - rb_int(6), true))
        end
        if ci == 2 && cj == 2
            push!(rows, (RB[ZM1, Z0, Z0, Z0, Z0], -Q - rb_int(6), true))
        end
        if !fm_rows_unsat(rows)
            fail("antipodes FM failed")
        end
        count += 1
    end
    return count
end

# ---------------- Exact Rational QF_LRA Block Verifier ----------------

const LinForm = Dict{String, RB} # "" represents constant term
const LinCons = Tuple{LinForm, Bool}

function lin_add(a::LinForm, b::LinForm, sgn::Int)::LinForm
    res = copy(a)
    sc = rb_int(sgn)
    for (k, v) in b
        nv = get(res, k, Z0) + sc * v
        if nv == Z0
            delete!(res, k)
        else
            res[k] = nv
        end
    end
    return res
end

function lin_scale(a::LinForm, c::RB)::LinForm
    res = LinForm()
    if c == Z0; return res; end
    for (k, v) in a
        res[k] = v * c
    end
    return res
end

function lin_is_const(a::LinForm)::Bool
    for k in keys(a)
        if !isempty(k); return false; end
    end
    return true
end

function parse_lra_atom(tok::String, params::Dict{String, RB})
    if haskey(params, tok); return params[tok]; end
    if occursin('/', tok)
        parts = split(tok, '/')
        if length(parts) == 2 && is_all_digits(parts[2])
            a_s = String(parts[1])
            if is_all_digits(a_s) || (!isempty(a_s) && a_s[1] == '-' && length(a_s) > 1 && is_all_digits(SubString(a_s, 2)))
                return RB(parse(BigInt, a_s), parse(BigInt, String(parts[2])))
            end
        end
    end
    if is_all_digits(tok) || (!isempty(tok) && tok[1] == '-' && length(tok) > 1 && is_all_digits(SubString(tok, 2)))
        return RB(parse(BigInt, tok), BigInt(1))
    end
    return nothing
end

function eval_lra_arith(e, params::Dict{String, RB})::Vector{Tuple{Vector{LinCons}, LinForm}}
    if e isa String
        fv = parse_lra_atom(e, params)
        if fv !== nothing
            lf = LinForm()
            if fv != Z0; lf[""] = fv; end
            return Tuple{Vector{LinCons}, LinForm}[(LinCons[], lf)]
        end
        lf = LinForm(e => Z1)
        return Tuple{Vector{LinCons}, LinForm}[(LinCons[], lf)]
    end
    if !(e isa Vector) || isempty(e); fail("malformed LRA arithmetic AST"); end
    op = e[1]
    if op == "+"
        br = Tuple{Vector{LinCons}, LinForm}[(LinCons[], LinForm())]
        for i in 2:length(e)
            ab = eval_lra_arith(e[i], params)
            nb = Tuple{Vector{LinCons}, LinForm}[]
            for (g1, l1) in br, (g2, l2) in ab
                push!(nb, (vcat(g1, g2), lin_add(l1, l2, 1)))
            end
            br = nb
        end
        return br
    elseif op == "-"
        if length(e) == 2
            ab = eval_lra_arith(e[2], params)
            return Tuple{Vector{LinCons}, LinForm}[(g, lin_scale(l, ZM1)) for (g, l) in ab]
        end
        br = eval_lra_arith(e[2], params)
        for i in 3:length(e)
            ab = eval_lra_arith(e[i], params)
            nb = Tuple{Vector{LinCons}, LinForm}[]
            for (g1, l1) in br, (g2, l2) in ab
                push!(nb, (vcat(g1, g2), lin_add(l1, l2, -1)))
            end
            br = nb
        end
        return br
    elseif op == "*"
        br = Tuple{Vector{LinCons}, LinForm}[(LinCons[], LinForm("" => Z1))]
        for i in 2:length(e)
            ab = eval_lra_arith(e[i], params)
            nb = Tuple{Vector{LinCons}, LinForm}[]
            for (g1, l1) in br, (g2, l2) in ab
                if lin_is_const(l1)
                    push!(nb, (vcat(g1, g2), lin_scale(l2, get(l1, "", Z0))))
                elseif lin_is_const(l2)
                    push!(nb, (vcat(g1, g2), lin_scale(l1, get(l2, "", Z0))))
                else
                    fail("nonlinear product in LRA")
                end
            end
            br = nb
        end
        return br
    elseif op == "/"
        if length(e) != 3; fail("malformed division in LRA"); end
        a_br = eval_lra_arith(e[2], params)
        b_br = eval_lra_arith(e[3], params)
        nb = Tuple{Vector{LinCons}, LinForm}[]
        for (g1, l1) in a_br, (g2, l2) in b_br
            if !lin_is_const(l2) || !haskey(l2, "") || l2[""] == Z0
                fail("non-constant or zero divisor in LRA")
            end
            push!(nb, (vcat(g1, g2), lin_scale(l1, Z1 // l2[""])))
        end
        return nb
    elseif op == "ite"
        if length(e) != 4; fail("malformed ite in LRA"); end
        ct = eval_lra_bool(e[2], params, false)
        cf = eval_lra_bool(e[2], params, true)
        tb = eval_lra_arith(e[3], params)
        fb = eval_lra_arith(e[4], params)
        out = Tuple{Vector{LinCons}, LinForm}[]
        for cg in ct, (g, l) in tb
            push!(out, (vcat(cg, g), l))
        end
        for cg in cf, (g, l) in fb
            push!(out, (vcat(cg, g), l))
        end
        return out
    else
        fail("unknown LRA arithmetic op: " * string(op))
    end
end

function eval_lra_bool(e, params::Dict{String, RB}, neg::Bool)::Vector{Vector{LinCons}}
    if !(e isa Vector) || isempty(e); fail("malformed LRA boolean AST"); end
    op = e[1]
    if op == "not"
        if length(e) != 2; fail("malformed not in LRA"); end
        return eval_lra_bool(e[2], params, !neg)
    elseif op == "and"
        if !neg
            dnf = Vector{LinCons}[LinCons[]]
            for i in 2:length(e)
                sub = eval_lra_bool(e[i], params, false)
                ndnf = Vector{LinCons}[]
                for a in dnf, b in sub
                    push!(ndnf, vcat(a, b))
                end
                dnf = ndnf
            end
            return dnf
        else
            out = Vector{LinCons}[]
            for i in 2:length(e)
                append!(out, eval_lra_bool(e[i], params, true))
            end
            return out
        end
    elseif op == "or"
        if !neg
            out = Vector{LinCons}[]
            for i in 2:length(e)
                append!(out, eval_lra_bool(e[i], params, false))
            end
            return out
        else
            dnf = Vector{LinCons}[LinCons[]]
            for i in 2:length(e)
                sub = eval_lra_bool(e[i], params, true)
                ndnf = Vector{LinCons}[]
                for a in dnf, b in sub
                    push!(ndnf, vcat(a, b))
                end
                dnf = ndnf
            end
            return dnf
        end
    elseif op == "<" || op == "<=" || op == ">" || op == ">=" || op == "="
        if length(e) != 3; fail("malformed comparison in LRA"); end
        lhs = eval_lra_arith(e[2], params)
        rhs = eval_lra_arith(e[3], params)
        eff = op
        if neg
            if op == "<"; eff = ">="
            elseif op == "<="; eff = ">"
            elseif op == ">"; eff = "<="
            elseif op == ">="; eff = "<"
            elseif op == "="; eff = "!="
            end
        end
        out = Vector{LinCons}[]
        for (g1, l1) in lhs, (g2, l2) in rhs
            d = lin_add(l1, l2, -1)
            base = vcat(g1, g2)
            if eff == "<"
                push!(out, vcat(base, LinCons[(d, true)]))
            elseif eff == "<="
                push!(out, vcat(base, LinCons[(d, false)]))
            elseif eff == ">"
                push!(out, vcat(base, LinCons[(lin_scale(d, ZM1), true)]))
            elseif eff == ">="
                push!(out, vcat(base, LinCons[(lin_scale(d, ZM1), false)]))
            elseif eff == "="
                push!(out, vcat(base, LinCons[(d, false), (lin_scale(d, ZM1), false)]))
            elseif eff == "!="
                push!(out, vcat(base, LinCons[(d, true)]))
                push!(out, vcat(base, LinCons[(lin_scale(d, ZM1), true)]))
            end
        end
        return out
    else
        fail("unknown LRA boolean op: " * string(op))
    end
end

function constraints_to_rows(cons::Vector{LinCons}, vlist::Vector{String})::Vector{FMRow}
    nv = length(vlist)
    vset = Set{String}(vlist)
    rows = Vector{FMRow}(undef, length(cons))
    for k in eachindex(cons)
        lf, st = cons[k]
        for sym in keys(lf)
            if sym != "" && !(sym in vset)
                fail("unknown LRA symbol: " * sym)
            end
        end
        coeff = Vector{RB}(undef, nv)
        for i in 1:nv
            coeff[i] = get(lf, vlist[i], Z0)
        end
        rows[k] = (coeff, -get(lf, "", Z0), st)
    end
    return rows
end

function verify_lra_blocks(blocks, params::Dict{String, RB})::Tuple{Int, Int}
    if !(blocks isa Vector) || length(blocks) != 45
        fail("expected 45 LRA margin blocks")
    end
    total_leaves = 0
    for idx in 1:45
        blk = blocks[idx]
        if !(blk isa Dict) || get(blk, "id", nothing) != BigInt(idx)
            fail("invalid LRA block id")
        end
        raw_vars = get(blk, "vars", nothing)
        asserts = get(blk, "asserts", nothing)
        if !(raw_vars isa Vector) || !(asserts isa Vector)
            fail("invalid LRA block structure")
        end
        vlist = String[String(v) for v in raw_vars]
        simple = LinCons[]
        comp = Vector{Vector{LinCons}}[]
        for a in asserts
            d = eval_lra_bool(a, params, false)
            if length(d) == 1
                append!(simple, d[1])
            else
                push!(comp, d)
            end
        end
        sort!(comp; by=length, alg=MergeSort)
        leaves_ref = Ref(0)
        function solve_rec(cur::Vector{LinCons}, ci::Int)::Bool
            if ci > length(comp)
                leaves_ref[] += 1
                return fm_rows_unsat(constraints_to_rows(cur, vlist))
            end
            for disj in comp[ci]
                nc = vcat(cur, disj)
                if fm_rows_unsat(constraints_to_rows(nc, vlist))
                    leaves_ref[] += 1
                    continue
                end
                if !solve_rec(nc, ci + 1)
                    return false
                end
            end
            return true
        end
        ok = fm_rows_unsat(constraints_to_rows(simple, vlist))
        if ok
            leaves_ref[] = 1
        else
            ok = solve_rec(simple, 1)
        end
        if !ok
            fail("LRA block failed UNSAT: " * string(get(blk, "name", "")))
        end
        total_leaves += leaves_ref[]
    end
    return (45, total_leaves)
end

# ---------------- Main Certificate Replay ----------------

function verify_certificate_obj(data, run_lra::Bool=true)
    if !(data isa Dict); fail("root JSON must be object"); end
    req_top = Set([
        "schema_version", "world_record_id", "constant_id", "bound_type",
        "unconditional", "sota_reference", "upstream_bridge", "parameters",
        "lra_margin_blocks",
    ])
    if Set(keys(data)) != req_top; fail("top-level schema keys mismatch"); end
    if data["schema_version"] != EXPECTED_SCHEMA; fail("schema_version mismatch"); end
    if data["world_record_id"] != "WR88"; fail("world_record_id mismatch"); end
    if data["constant_id"] != "C_95a"; fail("constant_id mismatch"); end
    if data["bound_type"] != "upper"; fail("bound_type mismatch"); end
    if data["unconditional"] !== false; fail("unconditional must be false for bridged C_95a certificate"); end

    sota_sha = sha256_str(canon_json(data["sota_reference"]))
    if sota_sha != EXPECTED_SOTA_SHA256; fail("sota_reference SHA-256 mismatch"); end
    bridge_sha = sha256_str(canon_json(data["upstream_bridge"]))
    if bridge_sha != EXPECTED_BRIDGE_SHA256; fail("upstream_bridge SHA-256 mismatch"); end
    lra_sha = sha256_str(canon_json(data["lra_margin_blocks"]))
    if lra_sha != EXPECTED_LRA_SHA256; fail("lra_margin_blocks SHA-256 mismatch"); end

    p = data["parameters"]
    if !(p isa Dict); fail("parameters must be object"); end
    req_p = Set([
        "quarter", "radius", "anchor_den", "anchor", "anchor_mid",
        "k_split", "overrun_eps", "odd", "steps", "short", "long",
        "junction", "aux_price_tight", "aux_price_formula",
        "bound", "gain_over_249_200", "gain_over_sota",
    ])
    if Set(keys(p)) != req_p; fail("parameter keys mismatch"); end

    total_checks = Ref(0)
    function chk(cat::String, cond::Bool, msg::String)
        if !cond; fail(cat * ": " * msg); end
        total_checks[] += 1
    end

    Q = parse_exact_rat(p["quarter"], "quarter")
    T_raw = p["radius"]
    anchor_den_raw = p["anchor_den"]
    anchor = p["anchor"]
    anchor_mid_raw = p["anchor_mid"]
    k_split = parse_exact_rat(p["k_split"], "k_split")
    eps = parse_exact_rat(p["overrun_eps"], "overrun_eps")
    n_raw = p["odd"]
    steps = p["steps"]
    short = parse_exact_rat(p["short"], "short")
    long_thr = parse_exact_rat(p["long"], "long")
    junction = parse_exact_rat(p["junction"], "junction")
    aux_price_tight = parse_exact_rat(p["aux_price_tight"], "aux_price_tight")
    aux_price_formula = parse_exact_rat(p["aux_price_formula"], "aux_price_formula")
    bound = parse_exact_rat(p["bound"], "bound")
    gain_xu = parse_exact_rat(p["gain_over_249_200"], "gain_over_249_200")
    gain_sota = parse_exact_rat(p["gain_over_sota"], "gain_over_sota")

    H = 2 * Q
    N = 4 * Q
    q = Q - rb_int(4)
    M = Q - rb_int(12)
    a = Q - rb_int(2)
    gamma = Q - rb_int(21)
    sota_bound = parse_exact_rat(data["sota_reference"]["live_main_bound"], "live_main_bound")

    # 1. Ratio & strict SOTA improvement
    chk("ratio", (N + Q - Z1) // N == bound, "bound formula mismatch")
    chk("ratio", bound < sota_bound && sota_bound < rb_frac(249, 200), "must strictly beat live SOTA and 249/200")
    chk("ratio", rb_frac(249, 200) - bound == gain_xu && gain_xu > Z0, "gain_over_249_200 mismatch")
    chk("ratio", sota_bound - bound == gain_sota && gain_sota > Z0, "gain_over_sota mismatch")
    chk("ratio", Q > rb_int(49) && Q < rb_int(50), "Q domain")
    chk("anchors", k_split > Z0, "k_split must be positive")
    chk("anchors", k_split >= rb_frac(418, 10), "k_split below supported 418/10 threshold")

    # 2. Strip & short-side exclusion
    chk("strip", is_strict_int(T_raw) && T_raw == 42 && rb_int(T_raw) + 2 * gamma == H, "T and gamma relation")
    T = Int(T_raw)
    T_r = rb_int(T)
    chk("strip", Q - rb_int(4) - T_r > Z0 && H - (Q - rb_int(4) - T_r) <= H - T_r + q - rb_int(6), "short-side separation")
    chk("strip", (Q + rb_int(2)) // rb_int(2) + rb_int(2) < Q - rb_int(10) && rb_int(4) + T_r < Q && T_r <= Q - rb_int(7), "short-side bounds")

    # 3. Both 47-edge odd cycles
    chk("cycles", is_strict_int(n_raw) && 2 * n_raw + 1 == 47 && Z0 < q // rb_int(n_raw) && q // rb_int(n_raw) <= rb_int(2), "odd cycle parameter")
    n = Int(n_raw)
    n_r = rb_int(n)
    cycle = RB[rb_int(2), a]
    for j in 0:(n - 1)
        push!(cycle, a - rb_int(j + 1) * q // n_r - Q)
        push!(cycle, a - rb_int(j + 1) * q // n_r)
    end
    rev_cycle = RB[-x for x in reverse(cycle)]
    for path in (cycle, rev_cycle)
        chk("cycles", path[1] == path[end] && all(rb_int(2) <= abs(x) <= a for x in path), "cycle label range")
        diffs = RB[path[i + 1] - path[i] for i in 1:(length(path) - 1)]
        q_cnt = count(d -> d == q, diffs)
        sum_mod = Z0
        for d in diffs
            m_d = mod(d, H)
            sum_mod += m_d
        end
        chk("cycles", q_cnt == 1 && sum_mod == rb_int(46) * Q, "cycle winding sum")
        for i in 1:(length(path) - 1)
            x = path[i]; y = path[i + 1]
            chk("cycles", y - x == q || (x * y < Z0 && Q <= abs(x - y) <= Q + rb_int(2)), "cycle edge length")
        end
    end

    # 4. Moving anchors
    chk("anchors", is_strict_int(anchor_den_raw) && anchor_den_raw > 0, "anchor_den positive int")
    chk("anchors", anchor isa Vector && length(anchor) == 3 && all(is_strict_int, anchor), "anchor triple")
    chk("anchors", is_strict_int(anchor_mid_raw), "anchor_mid int")
    aden = BigInt(anchor_den_raw)
    left_i = BigInt(anchor[1]); right_i = BigInt(anchor[2]); rad_i = BigInt(anchor[3]); mid_i = BigInt(anchor_mid_raw)
    left_edge = RB(left_i, aden)
    right_edge = RB(right_i, aden)
    radius = RB(rad_i, aden)
    mid_edge = RB(mid_i, aden)
    step = RB(BigInt(1), aden)
    max_gap = rb_frac(229, 10)

    chk("anchors", left_edge < right_edge && 2 * mid_i == left_i + right_i, "anchor ordering and exact midpoint")
    chk("anchors", Z0 <= left_edge - rb_int(2) <= radius, "left anchor reach")
    chk("anchors", max_gap + step // rb_int(2) <= radius, "rounding radius coverage")
    chk("anchors", Z0 <= a + Z1 - right_edge <= radius, "right anchor reach")
    chk("anchors", 2 * radius + step + rb_int(2 * T + 12) < H + T_r, "four-cycle anchor consistency")
    chk("anchors", rb_int(46) + step + k_split + rb_int(12) < H, "radius-23 transition below k_split")
    chk("anchors", Z0 < eps < rb_frac(1, 2) && T_r + rb_int(8) - Q <= eps, "full-period overrun bound")
    chk("anchors", Z0 <= a - mid_edge <= radius && Z0 <= mid_edge - rb_int(3) <= radius, "junction midpoint anchor reach")
    chk("anchors", right_edge - left_edge <= radius, "anchor interval diameter <= radius")
    chk("anchors", (left_edge - rb_int(2)) + (right_edge - left_edge) <= rb_int(25), "outer anchor sum <= 25 (left)")
    chk("anchors", (a + Z1 - right_edge) + (right_edge - left_edge) <= rb_int(25), "outer anchor sum <= 25 (right)")
    chk("anchors", (a - rb_int(4)) <= 2 * radius, "non-extreme retained span <= 2*radius")
    chk("anchors", left_edge - rb_frac(239, 10) <= rb_frac(11, 10), "left side-interval distance <= 1.1")
    chk("anchors", (a + Z1 - rb_frac(219, 10)) - right_edge <= rb_frac(11, 10), "right side-interval distance <= 1.1")

    # 5. Orientation & strict rise
    for k in (0, T)
        k_r = rb_int(k)
        W = H + k_r
        A = rb_frac(k, 2) + rb_int(3)
        b = rb_frac(k, 2) + rb_int(8)
        chk("anchors", rb_int(40 + 2 * k + 16) < W && radius + A < W // rb_int(2), "anchor lift uniqueness")
        chk("anchors", q + rb_int(4) * A <= W + eps && q + rb_int(2) * b == W - M, "three-anchor full increment")
        chk("orientation", 2 * b < 2 * M && rb_frac(75, 2) < M && 2 * b < M + rb_int(21), "orientation separation")
        chk("orientation", k_r + rb_int(8) < M + rb_frac(121, 10) && W - rb_int(3) * Q + rb_int(12) < long_thr, "orientation long threshold")
        chk("orientation", M + rb_frac(2, 10) + rb_frac(46, 10) - rb_frac(78, 10) < rb_int(35), "junction bound < 35")
        chk("orientation", W // rb_int(2) - k_r - junction == M - b + rb_frac(1, 5), "junction exact identity")
        chk("orientation", q + Z1 + rb_int(3) * A - W // rb_int(2) <= k_r + rb_int(8), "junction lower bound")
        for v in (
            rb_frac(2409, 100) + rb_int(2) + 2 * b + rb_frac(k, 2),
            max(rb_int(27), rb_frac(2409, 100) + rb_int(8)) + k_r + b,
            rb_frac(2209, 100) + k_r + rb_int(10) + b,
            rb_int(25) + rb_int(3) * A,
        )
            chk("rise", v - M < W // rb_int(2), "strict rise cross bound")
        end
    end
    chk("orientation", q - rb_frac(219, 10) <= rb_frac(2409, 100) && q - rb_frac(239, 10) <= rb_frac(2209, 100), "rise complement bounds")
    chk("orientation", 2 * (rb_int(50) + rb_frac(121, 10)) < H + rb_int(29) && 2 * q - rb_frac(121, 10) > rb_int(50) + rb_frac(121, 10), "large discrepancy wrap")
    chk("orientation", rb_int(40) < Q - rb_int(8) && rb_int(40) - M < short < rb_int(9), "short threshold")
    chk("orientation", rb_frac(379, 10) < M && rb_frac(71, 2) < M, "beta range vs M")
    chk("orientation", rb_frac(401, 100) < long_thr < M && long_thr == rb_frac(41, 10), "long threshold range")
    chk("orientation", Q - rb_int(48) + rb_int(42) + rb_int(2) == q && Q - rb_int(48) + long_thr + rb_int(4) <= H - q && a > rb_int(47), "retained descent T2")
    chk("orientation", M + rb_frac(1, 5) < q - rb_frac(46, 10) && q - rb_int(6) > rb_int(35) && H + q < N - a, "sharp junction inequalities")
    chk("orientation", Q - rb_int(10) > rb_frac(398, 10) && M > rb_frac(378, 10), "representative change margins")

    # 6. Inset
    chk("inset", Q + rb_int(24) < (Q - rb_int(12)) + (Q - rb_int(13)) && rb_int(3) * Q - rb_int(27) > H + rb_int(20), "additional label separation")
    for f in (rb_frac(2, 3), rb_int(2))
        r = rb_int(2) - f
        chk("inset", rb_int(4) + 2 * max(f, r) <= rb_int(7) + f // rb_int(2), "inset 1")
        chk("inset", rb_int(4) * f + r <= rb_int(8) && 2 * f <= rb_int(2) + f, "inset 2")
        chk("inset", rb_int(17) + f // rb_int(2) <= rb_int(18) && rb_int(17) + f // rb_int(2) + r <= rb_int(21) - f, "inset 3")
    end

    # 7. Winding grid
    chk("grid", steps isa Vector && length(steps) == n && all(x -> is_strict_int(x) && 199 <= x <= 200, steps), "grid steps format")
    steps_i = Int[Int(x) for x in steps]
    chk("grid", steps_i[1] == 200 && steps_i[2] == 200 && steps_i[end] == 200 && steps_i[end - 1] == 200, "outer two edges length 2")
    half = RB[rb_int(2)]
    for x in steps_i
        push!(half, half[end] + rb_frac(x, 100))
    end
    chk("grid", half[end] == a && steps_i == reverse(steps_i), "grid symmetry and endpoint")
    grid = vcat(RB[x - Q for x in half], half)

    g(idx::Int) = grid[mod(idx, 48) + 1] + rb_int(fld(idx, 48)) * H

    for i in 0:47
        chk("grid", g(i + 24) - g(i) == Q && g(i + 48) - g(i) == H, "grid half/full period")
        chk("grid", g(i + 23) - g(i) >= Q - rb_int(2) || g(i + 23) - g(i) == q, "grid 23-step lower bound")
        chk("grid", g(i + 15) - g(i) <= rb_int(32), "grid 15-step spread")
        for j in 24:45
            chk("grid", Q <= g(i + j) - g(i) <= H, "grid forward arc")
        end
        t_v = grid[i + 1]; v_v = grid[mod(i + 1, 48) + 1]
        s_v = grid[mod(i + 24, 48) + 1]; u_v = grid[mod(i + 25, 48) + 1]
        if t_v * v_v > Z0
            S_v = max(abs(s_v), abs(u_v))
            chk("grid", S_v == a || (rb_int(4) <= S_v <= Q - rb_int(4)), "grid antipode S range")
            chk("grid", min(abs(s_v), abs(u_v)) >= rb_int(6) || max(abs(s_v), abs(u_v)) <= rb_int(6), "grid antipode 6 boundary")
            if rb_int(5) <= S_v <= Q - rb_int(4)
                chk("grid", rb_int(4) <= min(abs(t_v), abs(v_v)) <= max(abs(t_v), abs(v_v)) <= a - rb_int(2), "grid retained interior")
            end
            if rb_int(19) < S_v < rb_int(21)
                chk("grid", abs(v_v - t_v) == rb_int(2), "grid length-2 edge for 19<S<21")
            end
        else
            chk("grid", abs(t_v) == abs(v_v) && (abs(t_v) == rb_int(2) || abs(t_v) == a), "grid junction symmetry")
        end
    end

    # 8. Tests, trials, terminal
    chk("tests", T_r + rb_int(14) < 2 * gamma && T_r + junction < 2 * (Q - rb_int(19)) && gamma > rb_int(27), "test gap margins")
    chk("tests", rb_int(20) + junction < Q - rb_int(10) && rb_int(18) + junction < M, "exit junction margins")
    chk("tests", Q - rb_int(18) > rb_frac(319, 10) > rb_int(30) && Q - rb_int(20) > rb_frac(299, 10) > rb_int(28), "h_f thresholds")
    chk("tests", rb_int(102) < H + rb_int(17), "extra label a'=S+2 separation")
    for f in (Z0, rb_int(2))
        r = rb_int(2) - f
        for (B, P_v, lo, hi) in (
            (rb_int(12), rb_int(18), rb_int(-4), rb_int(4)),
            (rb_int(18) + r, rb_int(20), Z0, rb_int(2)),
            (rb_int(12) + r, rb_int(19), rb_int(-4), rb_int(4)),
            (rb_int(18) + r, rb_int(21), rb_int(2), rb_int(4)),
        )
            chk("tests", B + f - P_v <= lo && hi <= P_v - rb_int(4), "T2 table")
        end
        chk("tests", rb_int(34) + f <= rb_int(40) - 2 * f && rb_int(17) + f // rb_int(2) + r <= rb_int(19), "boundary trial sum")
        chk("tests", rb_int(21) - f - rb_int(17) >= f && rb_int(8) + f + rb_int(9) <= rb_int(19), "boundary trial split")
        for shift in (rb_int(28), rb_int(32))
            for x in (rb_int(-19), rb_int(-17) - r, H - rb_int(17) - 2 * f, H - rb_int(17) - f)
                chk("trials", rb_int(44) <= abs(x - shift) <= rb_int(56), "auxiliary label distance")
            end
        end
    end
    price = min(rb_int(42), H - rb_int(58))
    chk("trials", price == aux_price_formula && H - price < rb_int(17) + price && rb_int(19) < price, "auxiliary exclusion price")
    chk("trials", aux_price_tight == rb_frac(2099, 50) && aux_price_formula <= aux_price_tight, "tight price relation")
    chk("terminal", Q - rb_int(20) > gamma && Q + rb_int(2) < 2 * gamma && Q - rb_int(18) > rb_int(31), "terminal gaps")
    chk("terminal", T_r + junction < rb_int(62) && H + T_r < N - Q, "terminal jump and width")

    # 9. Exact rational FM: descent (99) & antipodes (36)
    n_desc = verify_descent_fm(H, M, short, long_thr)
    chk("descent", n_desc == 99, "expected 99 descent FM proofs")
    n_anti = verify_antipodes_fm(Q)
    chk("antipodes", n_anti == 36, "expected 36 antipode FM proofs")

    # 10. Exact rational FM: 45x2 = 90 QF_LRA margin proofs
    n_lra_tight = 0; leaves_tight = 0
    n_lra_form = 0; leaves_form = 0
    if run_lra
        p_tight = Dict{String, RB}("Q" => Q, "LONG" => long_thr, "EPS" => eps, "PRICE" => aux_price_tight, "K_SPLIT" => k_split)
        p_form = Dict{String, RB}("Q" => Q, "LONG" => long_thr, "EPS" => eps, "PRICE" => aux_price_formula, "K_SPLIT" => k_split)
        n_lra_tight, leaves_tight = verify_lra_blocks(data["lra_margin_blocks"], p_tight)
        n_lra_form, leaves_form = verify_lra_blocks(data["lra_margin_blocks"], p_form)
        chk("lra_tight", n_lra_tight == 45, "45 tight LRA blocks")
        chk("lra_formula", n_lra_form == 45, "45 formula LRA blocks")
    end

    return (
        Q = Q, bound = bound, sota_bound = sota_bound, gain_xu = gain_xu, gain_sota = gain_sota,
        total_checks = total_checks[], n_desc = n_desc, n_anti = n_anti,
        n_lra_tight = n_lra_tight, leaves_tight = leaves_tight,
        n_lra_form = n_lra_form, leaves_form = leaves_form,
        sota_sha = sota_sha, bridge_sha = bridge_sha, lra_sha = lra_sha,
    )
end

function run_negative_controls(data)
    function expect_reject(tag::String, fn)
        try
            fn()
        catch e
            if e isa VerificationError; return; end
            rethrow(e)
        end
        fail("negative control FAILED to reject: " * tag)
    end

    param_muts = (
        ("quarter_50", "quarter", "50"),
        ("quarter_4990", "quarter", "499/10"),
        ("radius_41", "radius", BigInt(41)),
        ("radius_43", "radius", BigInt(43)),
        ("odd_22", "odd", BigInt(22)),
        ("long_4", "long", "4"),
        ("long_5", "long", "5"),
        ("short_2", "short", "2"),
        ("short_10", "short", "10"),
        ("junction_20", "junction", "20"),
        ("bound_sota", "bound", "24895/19996"),
        ("gain_sota_zero", "gain_over_sota", "0"),
        ("anchor_rad_hi", "anchor", Any[BigInt(24900), BigInt(26010), BigInt(22920)]),
        ("anchor_left_hi", "anchor", Any[BigInt(24920), BigInt(26010), BigInt(22905)]),
        ("k_split_hi", "k_split", "419/10"),
        ("k_split_low", "k_split", "0/1"),
        ("overrun_eps_lo", "overrun_eps", "1/100"),
        ("steps_all_200", "steps", Any[BigInt(200) for _ in 1:23]),
        ("steps_mid_199", "steps", Any[BigInt(x) for x in (200,200,200,199,199,199,200,200,199,200,200,199,200,200,199,200,200,199,199,199,200,200,200)]),
    )
    for (tag, key, val) in param_muts
        mut = deepcopy(data)
        mut["parameters"][key] = val
        expect_reject(tag, () -> verify_certificate_obj(mut, false))
    end

    m19 = deepcopy(data); m19["sota_reference"]["live_main_bound"] = "24854/19964"
    expect_reject("sota_tamper", () -> verify_certificate_obj(m19, false))

    m20 = deepcopy(data); m20["upstream_bridge"]["license_audit"] = "tampered"
    expect_reject("bridge_tamper", () -> verify_certificate_obj(m20, false))

    m21 = deepcopy(data); m21["lra_margin_blocks"][1]["name"] = "tampered"
    expect_reject("lra_tamper", () -> verify_certificate_obj(m21, false))

    m22 = deepcopy(data); m22["unconditional"] = true
    expect_reject("unconditional_spoof", () -> verify_certificate_obj(m22, false))

    expect_reject(
        "lra_block19_fail",
        () -> verify_lra_blocks(
            data["lra_margin_blocks"],
            Dict{String, RB}("Q" => rb_frac(4991, 100), "LONG" => rb_frac(41, 10), "EPS" => rb_frac(1, 100), "PRICE" => rb_frac(2091, 50), "K_SPLIT" => rb_frac(418, 10)),
        ),
    )

    expect_reject(
        "lra_block44_ksplit_fail",
        () -> verify_lra_blocks(
            data["lra_margin_blocks"],
            Dict{String, RB}("Q" => rb_frac(4991, 100), "LONG" => rb_frac(41, 10), "EPS" => rb_frac(9, 100), "PRICE" => rb_frac(2091, 50), "K_SPLIT" => rb_frac(0, 1)),
        ),
    )

    expect_reject("json_float_reject", () -> parse_strict_json(Vector{UInt8}(codeunits("{\"a\": 1.5}"))))

    return 26
end

function main()::Int
    if length(ARGS) != 1
        println("REJECTED: usage: verify_c95a_ub_engine2.jl <cert.json>")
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
        res = verify_certificate_obj(data, true)
        n_nc = run_negative_controls(data)
        println("STATUS: VERIFIED")
        println("WORLD_RECORD: WR88")
        println("CONSTANT: C_95a (upper, unconditional=false, Apache-2.0+MIT bridge)")
        println("CERT_SHA256: " * cert_sha)
        println("SOTA_SHA256: " * res.sota_sha)
        println("BRIDGE_SHA256: " * res.bridge_sha)
        println("LRA_SHA256: " * res.lra_sha)
        println("QUARTER_Q: " * frac_str(res.Q))
        println("CERTIFIED_BOUND: C_95a <= " * frac_str(res.bound))
        println("LIVE_SOTA_BOUND: " * frac_str(res.sota_bound))
        println("GAIN_OVER_249_200: " * frac_str(res.gain_xu))
        println("GAIN_OVER_SOTA: " * frac_str(res.gain_sota))
        println("TOTAL_EXACT_CHECKS: " * string(res.total_checks))
        println(
            "FM_PROOFS: descent=" * string(res.n_desc) *
            " antipodes=" * string(res.n_anti) *
            " lra_tight=" * string(res.n_lra_tight) * "(" * string(res.leaves_tight) * ")" *
            " lra_formula=" * string(res.n_lra_form) * "(" * string(res.leaves_form) * ")"
        )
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
