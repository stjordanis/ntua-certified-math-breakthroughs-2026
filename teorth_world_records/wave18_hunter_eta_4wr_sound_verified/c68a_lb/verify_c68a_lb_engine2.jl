#=
Engine 2 Independent Zero-Float Verifier for WR #63: C_68a LB (Korenblum's Constant).
100% pure stdlib Julia 1.12.7: ZERO using/import, ZERO @assert, ZERO BigFloat, ZERO Float16..64, ZERO float literals.
Strict recursive-descent JSON parser rejecting duplicate keys at any nesting level, decimal/scientific floats, NaN/Inf.
Exact 5-stage zero-float verification (200-bit outward-rounded non-negative Dyadic(BigInt, Int64)):
  Stage 4 & 5: Exact Rational{BigInt} Tail A (k >= k_A) and Exact Dyadic Tail B (k >= k_B).
  Stage 1: Every integer 0 <= k < k_cut verified directly for Conditions (A) and (B).
  Stage 2: Gap-free partition blocks_A of [k_cut, k_A - 1] via exact Rolle/chord C^2 bound on g_A(x).
  Stage 3: Gap-free partition blocks_B of [k_cut, k_B - 1] via exact Rolle/chord C^2 bound on g_B(x).
  Stage 6: 14 built-in adversarial negative controls (all must throw CertRejectError).
=#

struct CertRejectError <: Exception
    msg::String
end

# =====================================================================
# Strict Recursive-Descent Zero-Float JSON Parser (Zero External Deps)
# =====================================================================
mutable struct JsonScanner
    bytes::Vector{UInt8}
    pos::Int
    len::Int
end

function skip_ws!(sc::JsonScanner)
    while sc.pos <= sc.len
        b = sc.bytes[sc.pos]
        if b == UInt8(' ') || b == UInt8('\t') || b == UInt8('\n') || b == UInt8('\r')
            sc.pos += 1
        else
            break
        end
    end
end

function parse_json_string!(sc::JsonScanner)::String
    if sc.pos > sc.len || sc.bytes[sc.pos] != UInt8('"')
        throw(CertRejectError("Expected '\"' for JSON string"))
    end
    sc.pos += 1
    out = UInt8[]
    while sc.pos <= sc.len
        b = sc.bytes[sc.pos]
        sc.pos += 1
        if b == UInt8('"')
            return String(out)
        elseif b == UInt8('\\')
            if sc.pos > sc.len
                throw(CertRejectError("Unterminated escape in JSON string"))
            end
            e = sc.bytes[sc.pos]
            sc.pos += 1
            if e == UInt8('"') || e == UInt8('\\') || e == UInt8('/')
                push!(out, e)
            elseif e == UInt8('n')
                push!(out, UInt8('\n'))
            elseif e == UInt8('r')
                push!(out, UInt8('\r'))
            elseif e == UInt8('t')
                push!(out, UInt8('\t'))
            elseif e == UInt8('b')
                push!(out, UInt8('\b'))
            elseif e == UInt8('f')
                push!(out, UInt8('\f'))
            elseif e == UInt8('u')
                if sc.pos + 3 > sc.len
                    throw(CertRejectError("Truncated \\u escape"))
                end
                hex = String(sc.bytes[sc.pos:sc.pos+3])
                sc.pos += 4
                cp = tryparse(UInt32, hex; base=16)
                if cp === nothing
                    throw(CertRejectError("Invalid hex in \\u escape"))
                end
                append!(out, codeunits(string(Char(cp))))
            else
                throw(CertRejectError("Invalid JSON escape"))
            end
        elseif b < 0x20
            throw(CertRejectError("Unescaped control byte in JSON string"))
        else
            push!(out, b)
        end
    end
    throw(CertRejectError("Unterminated JSON string"))
end

function parse_json_number!(sc::JsonScanner)::BigInt
    start = sc.pos
    if sc.pos <= sc.len && sc.bytes[sc.pos] == UInt8('-')
        sc.pos += 1
    end
    if sc.pos > sc.len || sc.bytes[sc.pos] < UInt8('0') || sc.bytes[sc.pos] > UInt8('9')
        throw(CertRejectError("Invalid JSON number"))
    end
    if sc.bytes[sc.pos] == UInt8('0')
        sc.pos += 1
        if sc.pos <= sc.len && sc.bytes[sc.pos] >= UInt8('0') && sc.bytes[sc.pos] <= UInt8('9')
            throw(CertRejectError("Leading zero in JSON integer"))
        end
    else
        while sc.pos <= sc.len && sc.bytes[sc.pos] >= UInt8('0') && sc.bytes[sc.pos] <= UInt8('9')
            sc.pos += 1
        end
    end
    if sc.pos <= sc.len
        b = sc.bytes[sc.pos]
        if b == UInt8('.') || b == UInt8('e') || b == UInt8('E')
            throw(CertRejectError("JSON float literal rejected"))
        end
    end
    return parse(BigInt, String(sc.bytes[start:sc.pos-1]))
end

function parse_json_value!(sc::JsonScanner)
    skip_ws!(sc)
    if sc.pos > sc.len
        throw(CertRejectError("Unexpected EOF in JSON"))
    end
    b = sc.bytes[sc.pos]
    if b == UInt8('{')
        sc.pos += 1
        d = Dict{String,Any}()
        skip_ws!(sc)
        if sc.pos <= sc.len && sc.bytes[sc.pos] == UInt8('}')
            sc.pos += 1
            return d
        end
        while true
            skip_ws!(sc)
            k = parse_json_string!(sc)
            if haskey(d, k)
                throw(CertRejectError("Duplicate JSON key rejected: " * k))
            end
            skip_ws!(sc)
            if sc.pos > sc.len || sc.bytes[sc.pos] != UInt8(':')
                throw(CertRejectError("Expected ':' in JSON object"))
            end
            sc.pos += 1
            d[k] = parse_json_value!(sc)
            skip_ws!(sc)
            if sc.pos > sc.len
                throw(CertRejectError("Unterminated JSON object"))
            end
            c = sc.bytes[sc.pos]
            if c == UInt8('}')
                sc.pos += 1
                return d
            elseif c == UInt8(',')
                sc.pos += 1
            else
                throw(CertRejectError("Expected ',' or '}' in JSON object"))
            end
        end
    elseif b == UInt8('[')
        sc.pos += 1
        arr = Any[]
        skip_ws!(sc)
        if sc.pos <= sc.len && sc.bytes[sc.pos] == UInt8(']')
            sc.pos += 1
            return arr
        end
        while true
            push!(arr, parse_json_value!(sc))
            skip_ws!(sc)
            if sc.pos > sc.len
                throw(CertRejectError("Unterminated JSON array"))
            end
            c = sc.bytes[sc.pos]
            if c == UInt8(']')
                sc.pos += 1
                return arr
            elseif c == UInt8(',')
                sc.pos += 1
            else
                throw(CertRejectError("Expected ',' or ']' in JSON array"))
            end
        end
    elseif b == UInt8('"')
        return parse_json_string!(sc)
    elseif b == UInt8('-') || (b >= UInt8('0') && b <= UInt8('9'))
        return parse_json_number!(sc)
    elseif b == UInt8('t') && sc.pos + 3 <= sc.len && String(sc.bytes[sc.pos:sc.pos+3]) == "true"
        sc.pos += 4
        return true
    elseif b == UInt8('f') && sc.pos + 4 <= sc.len && String(sc.bytes[sc.pos:sc.pos+4]) == "false"
        sc.pos += 5
        return false
    elseif b == UInt8('n') && sc.pos + 3 <= sc.len && String(sc.bytes[sc.pos:sc.pos+3]) == "null"
        sc.pos += 4
        return nothing
    else
        throw(CertRejectError("Unexpected JSON token at byte " * string(sc.pos)))
    end
end

function load_strict_json(raw::String)
    bytes = Vector{UInt8}(codeunits(raw))
    sc = JsonScanner(bytes, 1, length(bytes))
    val = parse_json_value!(sc)
    skip_ws!(sc)
    if sc.pos <= sc.len
        throw(CertRejectError("Trailing garbage after JSON root"))
    end
    return val
end

const INT64_MIN_BIG = BigInt(typemin(Int64))
const INT64_MAX_BIG = BigInt(typemax(Int64))
const LIVE_SOTA_C68A_LB = BigInt(527550005) // BigInt(1000000000)

function parse_exact_int(val, name::String, lo::Int64=typemin(Int64), hi::Int64=typemax(Int64))::Int64
    if !(val isa BigInt) && !(val isa Int64)
        throw(CertRejectError("Field " * name * " must be exact integer"))
    end
    bv = BigInt(val)
    if bv < INT64_MIN_BIG || bv > INT64_MAX_BIG
        throw(CertRejectError("Field " * name * " overflows Int64"))
    end
    iv = Int64(bv)
    if iv < lo || iv > hi
        throw(CertRejectError("Field " * name * " out of range"))
    end
    return iv
end

function parse_exact_rat(val, name::String)::Rational{BigInt}
    if !(val isa String) || isempty(val)
        throw(CertRejectError("Field " * name * " must be rational string"))
    end
    for ch in val
        if ch == '.' || ch == 'e' || ch == 'E' || ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r'
            throw(CertRejectError("Field " * name * " contains forbidden float/whitespace syntax"))
        end
    end
    parts = split(val, '/')
    if length(parts) == 1
        n = tryparse(BigInt, String(parts[1]))
        if n === nothing
            throw(CertRejectError("Invalid integer rational in " * name))
        end
        return n // BigInt(1)
    elseif length(parts) == 2
        n = tryparse(BigInt, String(parts[1]))
        d = tryparse(BigInt, String(parts[2]))
        if n === nothing || d === nothing || d <= 0
            throw(CertRejectError("Invalid fraction in " * name))
        end
        return n // d
    else
        throw(CertRejectError("Malformed rational in " * name))
    end
end

# =====================================================================
# Exact Non-Negative Dyadic Arithmetic: m * 2^e (m::BigInt >= 0, e::Int64)
# =====================================================================
const DY_P = 200
struct Dyadic
    m::BigInt
    e::Int64
end

const DY_ZERO = Dyadic(BigInt(0), Int64(0))
const DY_ONE  = Dyadic(BigInt(1), Int64(0))
const DY_TWO  = Dyadic(BigInt(2), Int64(0))
const DY_EIGHT = Dyadic(BigInt(8), Int64(0))

@inline function blen(m::BigInt)::Int64
    return m == 0 ? Int64(0) : Int64(ndigits(m; base=2))
end

@inline function dy_norm_dn(m::BigInt, e::Int64, P::Int=DY_P)::Dyadic
    if m <= 0
        return DY_ZERO
    end
    bl = blen(m)
    if bl > P
        sh = bl - P
        return Dyadic(m >> sh, e + sh)
    end
    return Dyadic(m, e)
end

@inline function dy_norm_up(m::BigInt, e::Int64, P::Int=DY_P)::Dyadic
    if m <= 0
        return DY_ZERO
    end
    bl = blen(m)
    if bl > P
        sh = bl - P
        return Dyadic((m + ((BigInt(1) << sh) - BigInt(1))) >> sh, e + sh)
    end
    return Dyadic(m, e)
end

function dy_from_rat(num::BigInt, den::BigInt, P::Int=DY_P)::Tuple{Dyadic,Dyadic}
    if num < 0 || den <= 0
        throw(CertRejectError("dy_from_rat requires num>=0, den>0"))
    end
    if num == 0
        return (DY_ZERO, DY_ZERO)
    end
    e = blen(num) - blen(den) - Int64(P)
    if e <= 0
        ns = num << (-e)
        ds = den
    else
        ns = num
        ds = den << e
    end
    return (dy_norm_dn(fld(ns, ds), e, P), dy_norm_up(cld(ns, ds), e, P))
end

@inline function dy_from_frac(f::Rational{BigInt}, P::Int=DY_P)::Tuple{Dyadic,Dyadic}
    return dy_from_rat(numerator(f), denominator(f), P)
end

@inline function dy_cmp(a::Dyadic, b::Dyadic)::Int
    if a.m == 0
        return b.m == 0 ? 0 : -1
    end
    if b.m == 0
        return 1
    end
    t1 = blen(a.m) + a.e
    t2 = blen(b.m) + b.e
    if t1 != t2
        return t1 > t2 ? 1 : -1
    end
    if a.e >= b.e
        v1 = a.m << (a.e - b.e)
        v2 = b.m
    else
        v1 = a.m
        v2 = b.m << (b.e - a.e)
    end
    return v1 > v2 ? 1 : (v1 < v2 ? -1 : 0)
end

@inline dy_gt(a::Dyadic, b::Dyadic)::Bool = dy_cmp(a, b) > 0

@inline function dy_mul_dn(a::Dyadic, b::Dyadic, P::Int=DY_P)::Dyadic
    if a.m == 0 || b.m == 0
        return DY_ZERO
    end
    return dy_norm_dn(a.m * b.m, a.e + b.e, P)
end

@inline function dy_mul_up(a::Dyadic, b::Dyadic, P::Int=DY_P)::Dyadic
    if a.m == 0 || b.m == 0
        return DY_ZERO
    end
    return dy_norm_up(a.m * b.m, a.e + b.e, P)
end

@inline function dy_div_dn(a::Dyadic, b::Dyadic, P::Int=DY_P)::Dyadic
    if b.m <= 0
        throw(CertRejectError("Division by zero in dy_div_dn"))
    end
    if a.m == 0
        return DY_ZERO
    end
    s = max(Int64(0), Int64(P) + blen(b.m) - blen(a.m) + Int64(2))
    return dy_norm_dn(fld(a.m << s, b.m), a.e - b.e - s, P)
end

@inline function dy_div_up(a::Dyadic, b::Dyadic, P::Int=DY_P)::Dyadic
    if b.m <= 0
        throw(CertRejectError("Division by zero in dy_div_up"))
    end
    if a.m == 0
        return DY_ZERO
    end
    s = max(Int64(0), Int64(P) + blen(b.m) - blen(a.m) + Int64(2))
    return dy_norm_up(cld(a.m << s, b.m), a.e - b.e - s, P)
end

function dy_add_dn(a::Dyadic, b::Dyadic, P::Int=DY_P)::Dyadic
    if a.m == 0
        return dy_norm_dn(b.m, b.e, P)
    end
    if b.m == 0
        return dy_norm_dn(a.m, a.e, P)
    end
    m1, e1 = a.m, a.e
    m2, e2 = b.m, b.e
    t1 = blen(m1) + e1
    t2 = blen(m2) + e2
    if t2 > t1
        m1, e1, t1, m2, e2, t2 = m2, e2, t2, m1, e1, t1
    end
    e_low = max(min(e1, e2), t1 - Int64(P + 8))
    a1 = e1 >= e_low ? (m1 << (e1 - e_low)) : ((e_low - e1) >= blen(m1) ? BigInt(0) : (m1 >> (e_low - e1)))
    a2 = e2 >= e_low ? (m2 << (e2 - e_low)) : ((e_low - e2) >= blen(m2) ? BigInt(0) : (m2 >> (e_low - e2)))
    return dy_norm_dn(a1 + a2, e_low, P)
end

function dy_add_up(a::Dyadic, b::Dyadic, P::Int=DY_P)::Dyadic
    if a.m == 0
        return dy_norm_up(b.m, b.e, P)
    end
    if b.m == 0
        return dy_norm_up(a.m, a.e, P)
    end
    m1, e1 = a.m, a.e
    m2, e2 = b.m, b.e
    t1 = blen(m1) + e1
    t2 = blen(m2) + e2
    if t2 > t1
        m1, e1, t1, m2, e2, t2 = m2, e2, t2, m1, e1, t1
    end
    e_low = max(min(e1, e2), t1 - Int64(P + 8))
    if e1 >= e_low
        a1 = m1 << (e1 - e_low)
    else
        s1 = e_low - e1
        a1 = s1 >= blen(m1) ? BigInt(1) : ((m1 + ((BigInt(1) << s1) - BigInt(1))) >> s1)
    end
    if e2 >= e_low
        a2 = m2 << (e2 - e_low)
    else
        s2 = e_low - e2
        a2 = s2 >= blen(m2) ? BigInt(1) : ((m2 + ((BigInt(1) << s2) - BigInt(1))) >> s2)
    end
    return dy_norm_up(a1 + a2, e_low, P)
end

function dy_sub_dn(a::Dyadic, b::Dyadic, P::Int=DY_P)::Dyadic
    if dy_cmp(a, b) <= 0
        return DY_ZERO
    end
    if b.m == 0
        return dy_norm_dn(a.m, a.e, P)
    end
    m1, e1 = a.m, a.e
    m2, e2 = b.m, b.e
    t1 = blen(m1) + e1
    e_low = max(min(e1, e2), t1 - Int64(P + 32))
    a1 = e1 >= e_low ? (m1 << (e1 - e_low)) : ((e_low - e1) >= blen(m1) ? BigInt(0) : (m1 >> (e_low - e1)))
    if e2 >= e_low
        a2 = m2 << (e2 - e_low)
    else
        s2 = e_low - e2
        a2 = s2 >= blen(m2) ? BigInt(1) : ((m2 + ((BigInt(1) << s2) - BigInt(1))) >> s2)
    end
    if a1 <= a2
        return DY_ZERO
    end
    return dy_norm_dn(a1 - a2, e_low, P)
end

function dy_sub_up(a::Dyadic, b::Dyadic, P::Int=DY_P)::Dyadic
    if dy_cmp(a, b) <= 0
        return DY_ZERO
    end
    if b.m == 0
        return dy_norm_up(a.m, a.e, P)
    end
    m1, e1 = a.m, a.e
    m2, e2 = b.m, b.e
    t1 = blen(m1) + e1
    e_low = max(min(e1, e2), t1 - Int64(P + 32))
    if e1 >= e_low
        a1 = m1 << (e1 - e_low)
    else
        s1 = e_low - e1
        a1 = s1 >= blen(m1) ? BigInt(1) : ((m1 + ((BigInt(1) << s1) - BigInt(1))) >> s1)
    end
    a2 = e2 >= e_low ? (m2 << (e2 - e_low)) : ((e_low - e2) >= blen(m2) ? BigInt(0) : (m2 >> (e_low - e2)))
    if a1 <= a2
        return DY_ZERO
    end
    return dy_norm_up(a1 - a2, e_low, P)
end

function dy_pow_dn(base_lo::Dyadic, exp::Int64, P::Int=DY_P)::Dyadic
    if exp < 0
        throw(CertRejectError("Negative exponent in dy_pow_dn"))
    end
    res = DY_ONE
    b = base_lo
    e = exp
    while e > 0
        if (e & 1) == 1
            res = dy_mul_dn(res, b, P)
        end
        e >>= 1
        if e > 0
            b = dy_mul_dn(b, b, P)
        end
    end
    return res
end

function dy_pow_up(base_hi::Dyadic, exp::Int64, P::Int=DY_P)::Dyadic
    if exp < 0
        throw(CertRejectError("Negative exponent in dy_pow_up"))
    end
    res = DY_ONE
    b = base_hi
    e = exp
    while e > 0
        if (e & 1) == 1
            res = dy_mul_up(res, b, P)
        end
        e >>= 1
        if e > 0
            b = dy_mul_up(b, b, P)
        end
    end
    return res
end

function dy_neg_ln_iv(y_iv::Tuple{Dyadic,Dyadic}, N_terms::Int=180, P::Int=DY_P)::Tuple{Dyadic,Dyadic}
    yl, yh = y_iv
    if !dy_gt(yl, DY_ZERO) || dy_cmp(yh, DY_ONE) > 0 || dy_cmp(yl, yh) > 0
        throw(CertRejectError("dy_neg_ln_iv domain violation"))
    end
    if dy_cmp(yl, DY_ONE) == 0 && dy_cmp(yh, DY_ONE) == 0
        return (DY_ZERO, DY_ZERO)
    end
    z_lo = dy_div_dn(dy_sub_dn(DY_ONE, yh, P), dy_add_up(DY_ONE, yh, P), P)
    z_hi = dy_div_up(dy_sub_up(DY_ONE, yl, P), dy_add_dn(DY_ONE, yl, P), P)
    z2_lo = dy_mul_dn(z_lo, z_lo, P)
    z2_hi = dy_mul_up(z_hi, z_hi, P)
    if !dy_gt(DY_ONE, z2_hi)
        throw(CertRejectError("dy_neg_ln_iv requires z^2 < 1"))
    end
    p_lo, p_hi = z_lo, z_hi
    s_lo, s_hi = DY_ZERO, DY_ZERO
    for m in 0:(N_terms - 1)
        den = Dyadic(BigInt(2 * m + 1), Int64(0))
        s_lo = dy_add_dn(s_lo, dy_div_dn(p_lo, den, P), P)
        s_hi = dy_add_up(s_hi, dy_div_up(p_hi, den, P), P)
        p_lo = dy_mul_dn(p_lo, z2_lo, P)
        p_hi = dy_mul_up(p_hi, z2_hi, P)
    end
    tail_den_lo = dy_mul_dn(Dyadic(BigInt(2 * N_terms + 1), Int64(0)), dy_sub_dn(DY_ONE, z2_hi, P), P)
    if !dy_gt(tail_den_lo, DY_ZERO)
        throw(CertRejectError("dy_neg_ln_iv tail denominator non-positive"))
    end
    tail_hi = dy_div_up(p_hi, tail_den_lo, P)
    s_hi = dy_add_up(s_hi, tail_hi, P)
    return (dy_mul_dn(DY_TWO, s_lo, P), dy_mul_up(DY_TWO, s_hi, P))
end

function phi_dy_enclosure(x_iv::Tuple{Dyadic,Dyadic}, q_iv::Tuple{Dyadic,Dyadic}, N_factors::Int64, P::Int=DY_P)::Tuple{Dyadic,Dyadic}
    xl, xh = x_iv
    ql, qh = q_iv
    if !(dy_gt(xl, DY_ZERO) && dy_gt(DY_ONE, xh) && dy_gt(ql, DY_ZERO) && dy_gt(DY_ONE, qh))
        throw(CertRejectError("phi_dy_enclosure requires x, q strictly in (0, 1)"))
    end
    lo = DY_ONE
    hi = DY_ONE
    xq_lo, xq_hi = xl, xh
    for _ in 1:N_factors
        if !dy_gt(DY_ONE, xq_hi)
            throw(CertRejectError("phi_dy_enclosure factor >= 1"))
        end
        num_lo = dy_sub_dn(DY_ONE, xq_hi, P)
        num_hi = dy_sub_up(DY_ONE, xq_lo, P)
        den_lo = dy_add_dn(DY_ONE, xq_lo, P)
        den_hi = dy_add_up(DY_ONE, xq_hi, P)
        lo = dy_mul_dn(lo, dy_div_dn(num_lo, den_hi, P), P)
        hi = dy_mul_up(hi, dy_div_up(num_hi, den_lo, P), P)
        xq_lo = dy_mul_dn(xq_lo, ql, P)
        xq_hi = dy_mul_up(xq_hi, qh, P)
    end
    if !dy_gt(DY_ONE, dy_mul_up(DY_TWO, xq_hi, P))
        throw(CertRejectError("phi_dy_enclosure tail requires 2*x*q^N < 1"))
    end
    den_tail_lo = dy_mul_dn(dy_sub_dn(DY_ONE, xq_hi, P), dy_sub_dn(DY_ONE, qh, P), P)
    eps_hi = dy_div_up(dy_mul_up(DY_TWO, xq_hi, P), den_tail_lo, P)
    if !dy_gt(DY_ONE, eps_hi)
        throw(CertRejectError("phi_dy_enclosure tail epsilon >= 1"))
    end
    lo_final = dy_mul_dn(lo, dy_sub_dn(DY_ONE, eps_hi, P), P)
    if !dy_gt(lo_final, DY_ZERO)
        throw(CertRejectError("phi_dy_enclosure lower bound <= 0"))
    end
    return (lo_final, hi)
end

function fmt_rat_dp(f::Rational{BigInt}, dp::Int=10)::String
    scale = BigInt(10) ^ dp
    scaled = fld(numerator(f) * scale, denominator(f))
    whole = fld(scaled, scale)
    rem = scaled - whole * scale
    rem_str = lpad(string(rem), dp, '0')
    return string(whole) * "." * rem_str
end

function verify_cert(cert)::Dict{String,Any}
    if !(cert isa Dict{String,Any})
        throw(CertRejectError("Root JSON must be an object"))
    end
    if get(cert, "schema_version", nothing) != "hunter_eta_c68a_lb_v1"
        throw(CertRejectError("Invalid schema_version"))
    end
    if get(cert, "constant_id", nothing) != "C_68a" || get(cert, "side", nothing) != "lower_bound"
        throw(CertRejectError("Invalid constant_id or side"))
    end

    claimed_c = parse_exact_rat(get(cert, "claimed_lower_bound", nothing), "claimed_lower_bound")
    params = get(cert, "parameters", nothing)
    if !(params isa Dict{String,Any})
        throw(CertRejectError("parameters must be an object"))
    end
    c_frac = parse_exact_rat(get(params, "c", nothing), "parameters.c")
    if c_frac != claimed_c
        throw(CertRejectError("claimed_lower_bound does not match parameters.c"))
    end
    zero_r = BigInt(0) // BigInt(1)
    one_r  = BigInt(1) // BigInt(1)
    if !(zero_r < c_frac < one_r)
        throw(CertRejectError("c must satisfy 0 < c < 1"))
    end
    if !(c_frac > LIVE_SOTA_C68A_LB)
        throw(CertRejectError("c does not strictly beat live SOTA"))
    end

    q_frac  = c_frac * c_frac
    R_frac  = parse_exact_rat(get(params, "R", nothing), "parameters.R")
    r1_frac = parse_exact_rat(get(params, "r1_tail_B", nothing), "parameters.r1_tail_B")
    r2_frac = parse_exact_rat(get(params, "r2_tail_B", nothing), "parameters.r2_tail_B")
    if !(q_frac < R_frac < r1_frac < r2_frac < one_r)
        throw(CertRejectError("Must satisfy q < R < r1 < r2 < 1"))
    end

    N_phi = parse_exact_int(get(params, "N_phi_factors", nothing), "N_phi_factors", Int64(1), Int64(10000))
    k_cut = parse_exact_int(get(params, "k_cut_exact", nothing), "k_cut_exact", Int64(1), Int64(10000000))
    k_A   = parse_exact_int(get(params, "k_A_tail", nothing), "k_A_tail", k_cut + Int64(1), Int64(1000000000000))
    k_B   = parse_exact_int(get(params, "k_B_tail", nothing), "k_B_tail", k_cut + Int64(1), Int64(1000000000000))

    rad_raw = get(cert, "radial_atoms", nothing)
    ker_raw = get(cert, "kernel_atoms", nothing)
    if !(rad_raw isa Vector{Any}) || isempty(rad_raw)
        throw(CertRejectError("radial_atoms must be non-empty list"))
    end
    if !(ker_raw isa Vector{Any}) || isempty(ker_raw)
        throw(CertRejectError("kernel_atoms must be non-empty list"))
    end

    n_rad = length(rad_raw)
    rad_t = Vector{Rational{BigInt}}(undef, n_rad)
    rad_w = Vector{Rational{BigInt}}(undef, n_rad)
    w_R_total = zero_r
    for i in 1:n_rad
        item = rad_raw[i]
        if !(item isa Dict{String,Any})
            throw(CertRejectError("radial_atoms item must be object"))
        end
        tf = parse_exact_rat(get(item, "t", nothing), "radial_atoms.t")
        wf = parse_exact_rat(get(item, "w", nothing), "radial_atoms.w")
        if !(q_frac <= tf <= R_frac) || wf <= zero_r
            throw(CertRejectError("radial_atoms domain violation"))
        end
        if tf == R_frac
            w_R_total += wf
        end
        rad_t[i] = tf
        rad_w[i] = wf
    end
    if w_R_total <= zero_r
        throw(CertRejectError("Must include positive radial atom at t == R"))
    end

    n_ker = length(ker_raw)
    ker_s = Vector{Rational{BigInt}}(undef, n_ker)
    ker_v = Vector{Rational{BigInt}}(undef, n_ker)
    for j in 1:n_ker
        item = ker_raw[j]
        if !(item isa Dict{String,Any})
            throw(CertRejectError("kernel_atoms item must be object"))
        end
        sf = parse_exact_rat(get(item, "s", nothing), "kernel_atoms.s")
        vf = parse_exact_rat(get(item, "v", nothing), "kernel_atoms.v")
        if sf <= zero_r || vf <= zero_r
            throw(CertRejectError("kernel_atoms domain violation"))
        end
        ker_s[j] = sf
        ker_v[j] = vf
    end

    function parse_blocks(raw, name::String, start_k::Int64, end_k::Int64)::Vector{Tuple{Int64,Int64}}
        if !(raw isa Vector{Any}) || isempty(raw)
            throw(CertRejectError(name * " must be non-empty list"))
        end
        out = Vector{Tuple{Int64,Int64}}(undef, length(raw))
        expected = start_k
        for idx in 1:length(raw)
            pair = raw[idx]
            if !(pair isa Vector{Any}) || length(pair) != 2
                throw(CertRejectError(name * " entry must be [L, U]"))
            end
            L = parse_exact_int(pair[1], name * ".L", start_k, end_k)
            U = parse_exact_int(pair[2], name * ".U", L, end_k)
            if L != expected
                throw(CertRejectError(name * " gap/overlap detected"))
            end
            out[idx] = (L, U)
            expected = U + Int64(1)
        end
        if expected != end_k + Int64(1)
            throw(CertRejectError(name * " does not cover up to end_k"))
        end
        return out
    end

    blocks_A = parse_blocks(get(cert, "blocks_A", nothing), "blocks_A", k_cut, k_A - Int64(1))
    blocks_B = parse_blocks(get(cert, "blocks_B", nothing), "blocks_B", k_cut, k_B - Int64(1))

    # Fundamental exact Dyadic enclosures
    c_iv   = dy_from_frac(c_frac)
    q_iv   = dy_from_frac(q_frac)
    R_iv   = dy_from_frac(R_frac)
    omR_iv = dy_from_frac(one_r - R_frac)
    invR_iv = dy_from_frac(one_r / R_frac)

    phi_c = phi_dy_enclosure(c_iv, q_iv, N_phi)
    kappa_iv = (dy_mul_dn(phi_c[1], phi_c[1]), dy_mul_up(phi_c[2], phi_c[2]))

    rad_t_iv = [dy_from_frac(rad_t[i]) for i in 1:n_rad]
    rad_w_iv = [dy_from_frac(rad_w[i]) for i in 1:n_rad]
    ker_s_iv = [dy_from_frac(ker_s[j]) for j in 1:n_ker]
    ker_v1s_iv = [dy_from_frac(ker_v[j] * (one_r + ker_s[j])) for j in 1:n_ker]

    wb_hi = Vector{Dyadic}(undef, n_rad)
    for i in 1:n_rad
        tf = rad_t[i]
        if tf == q_frac
            b_hi = DY_ONE
        else
            p1 = phi_dy_enclosure(dy_from_frac(q_frac * tf), q_iv, N_phi)
            p2 = phi_dy_enclosure(dy_from_frac(q_frac / tf), q_iv, N_phi)
            rat_iv = dy_from_frac((one_r - tf) / (one_r + tf))
            sig_lo = dy_mul_dn(dy_mul_dn(kappa_iv[1], rat_iv[1]), dy_mul_dn(p1[1], p2[1]))
            sig_hi = dy_mul_up(dy_mul_up(kappa_iv[2], rat_iv[2]), dy_mul_up(p1[2], p2[2]))
            if !dy_gt(DY_ONE, sig_hi)
                throw(CertRejectError("sigma(t) >= 1 encountered"))
            end
            b_hi = dy_div_up(dy_sub_up(DY_ONE, sig_lo), dy_add_dn(DY_ONE, sig_lo))
            if dy_cmp(b_hi, DY_ONE) > 0
                b_hi = DY_ONE
            end
        end
        wb_hi[i] = dy_mul_up(rad_w_iv[i][2], b_hi)
    end

    pR1 = phi_dy_enclosure(dy_from_frac(q_frac * R_frac), q_iv, N_phi)
    pR2 = phi_dy_enclosure(dy_from_frac(q_frac / R_frac), q_iv, N_phi)
    kR_lo = dy_mul_dn(dy_mul_dn(dy_div_dn(kappa_iv[1], DY_TWO), pR1[1]), pR2[1])
    gR_lo = dy_div_dn(dy_mul_dn(DY_TWO, kR_lo), dy_add_up(DY_ONE, dy_mul_up(kR_lo, omR_iv[2])))
    if !dy_gt(gR_lo, DY_ZERO)
        throw(CertRejectError("gR_lo <= 0"))
    end

    C_nu_hi = DY_ZERO
    for j in 1:n_ker
        term_hi = dy_from_frac(ker_v[j] * (one_r + ker_s[j]) / ker_s[j])[2]
        C_nu_hi = dy_add_up(C_nu_hi, term_hi)
    end

    # =====================================================================
    # STAGE 4 & 5: Exact Tail A (k >= k_A) and Exact Tail B (k >= k_B)
    # =====================================================================
    if !(w_R_total * (BigInt(k_A) + BigInt(1)) > R_frac)
        throw(CertRejectError("Stage 4 Tail A failed"))
    end

    c_tail_lo = dy_mul_dn(gR_lo, dy_from_frac((one_r - r2_frac) * (r2_frac - r1_frac))[1])
    q_r1_hi = dy_from_frac(q_frac / r1_frac)[2]
    if !dy_gt(DY_ONE, q_r1_hi)
        throw(CertRejectError("Stage 5 Tail B requires q/r1 < 1"))
    end
    rhs_B_hi = dy_mul_up(C_nu_hi, dy_pow_up(q_r1_hi, k_B))
    for i in 1:n_rad
        t_r1_hi = dy_from_frac(rad_t[i] / r1_frac)[2]
        if !dy_gt(DY_ONE, t_r1_hi)
            throw(CertRejectError("Stage 5 Tail B requires t_i/r1 < 1"))
        end
        rhs_B_hi = dy_add_up(rhs_B_hi, dy_mul_up(rad_w_iv[i][2], dy_pow_up(t_r1_hi, k_B)))
    end
    if !dy_gt(c_tail_lo, rhs_B_hi)
        throw(CertRejectError("Stage 5 Tail B failed"))
    end

    # =====================================================================
    # STAGE 1: Exact Low Degrees 0 <= k < k_cut
    # =====================================================================
    t_pow_lo = fill(DY_ONE, n_rad)
    t_pow_hi = fill(DY_ONE, n_rad)
    R_kp1_lo, R_kp1_hi = R_iv
    q_k_lo, q_k_hi = DY_ONE, DY_ONE

    for k in Int64(0):(k_cut - Int64(1))
        kp1_big = BigInt(k) + BigInt(1)
        kp1 = Dyadic(kp1_big, Int64(0))
        kp1kp2 = Dyadic(kp1_big * (kp1_big + BigInt(1)), Int64(0))
        tau_lo = dy_div_dn(R_kp1_lo, kp1)
        tau_hi = dy_div_up(R_kp1_hi, kp1)

        sA_lo = DY_ZERO
        sB_hi = DY_ZERO
        for i in 1:n_rad
            sA_lo = dy_add_dn(sA_lo, dy_mul_dn(rad_w_iv[i][1], t_pow_lo[i]))
            sB_hi = dy_add_up(sB_hi, dy_mul_up(wb_hi[i], t_pow_hi[i]))
        end
        nu_lo = DY_ZERO
        nu_hi = DY_ZERO
        for j in 1:n_ker
            nu_lo = dy_add_dn(nu_lo, dy_div_dn(dy_mul_dn(ker_v1s_iv[j][1], q_k_lo), dy_add_up(q_k_hi, ker_s_iv[j][2])))
            nu_hi = dy_add_up(nu_hi, dy_div_up(dy_mul_up(ker_v1s_iv[j][2], q_k_hi), dy_add_dn(q_k_lo, ker_s_iv[j][1])))
        end
        if !dy_gt(dy_add_dn(sA_lo, nu_lo), tau_hi)
            throw(CertRejectError("Stage 1 Condition A failed at k=" * string(k)))
        end
        term_J_hi = dy_mul_up(R_kp1_hi, dy_add_up(DY_ONE, dy_mul_up(kp1, omR_iv[2])))
        num_J_lo = dy_sub_dn(DY_ONE, term_J_hi)
        J_lo = num_J_lo.m > 0 ? dy_div_dn(dy_mul_dn(gR_lo, num_J_lo), kp1kp2) : DY_ZERO
        if !dy_gt(dy_add_dn(tau_lo, J_lo), dy_add_up(sB_hi, nu_hi))
            throw(CertRejectError("Stage 1 Condition B failed at k=" * string(k)))
        end
        for i in 1:n_rad
            t_pow_lo[i] = dy_mul_dn(t_pow_lo[i], rad_t_iv[i][1])
            t_pow_hi[i] = dy_mul_up(t_pow_hi[i], rad_t_iv[i][2])
        end
        R_kp1_lo = dy_mul_dn(R_kp1_lo, R_iv[1])
        R_kp1_hi = dy_mul_up(R_kp1_hi, R_iv[2])
        q_k_lo = dy_mul_dn(q_k_lo, q_iv[1])
        q_k_hi = dy_mul_up(q_k_hi, q_iv[2])
    end

    # =====================================================================
    # STAGE 2 & 3: Exact Rolle/Chord C^2 Block Checks
    # =====================================================================
    gamma_hi = dy_neg_ln_iv(R_iv, 180)[2]
    sq_iv = dy_from_frac(q_frac / R_frac)
    alpha_q_iv = dy_neg_ln_iv(sq_iv, 180)
    s_iv_list = [dy_from_frac(rad_t[i] / R_frac) for i in 1:n_rad]
    is_at_R = [rad_t[i] == R_frac for i in 1:n_rad]
    alpha_iv_list = [is_at_R[i] ? (DY_ZERO, DY_ZERO) : dy_neg_ln_iv(s_iv_list[i], 180) for i in 1:n_rad]

    function gA_lo_at(x::Int64)::Tuple{Bool,Dyadic}
        s_lo = DY_ZERO
        for i in 1:n_rad
            p_lo = is_at_R[i] ? DY_ONE : dy_pow_dn(s_iv_list[i][1], x)
            s_lo = dy_add_dn(s_lo, dy_mul_dn(rad_w_iv[i][1], p_lo))
        end
        val_lo = dy_mul_dn(Dyadic(BigInt(x) + BigInt(1), Int64(0)), s_lo)
        if !dy_gt(val_lo, R_iv[2])
            return (false, DY_ZERO)
        end
        return (true, dy_sub_dn(val_lo, R_iv[2]))
    end

    for (b_idx, (L, U)) in enumerate(blocks_A)
        okL, gL = gA_lo_at(L)
        if !okL
            throw(CertRejectError("Stage 2 blocks_A failed gA(L) at index " * string(b_idx)))
        end
        if L == U
            continue
        end
        okU, gU = gA_lo_at(U)
        if !okU
            throw(CertRejectError("Stage 2 blocks_A failed gA(U) at index " * string(b_idx)))
        end
        g_min = dy_cmp(gL, gU) <= 0 ? gL : gU
        M2 = DY_ZERO
        Up1 = Dyadic(BigInt(U) + BigInt(1), Int64(0))
        for i in 1:n_rad
            if is_at_R[i]
                continue
            end
            a_hi = alpha_iv_list[i][2]
            ua = dy_mul_up(Up1, a_hi)
            if dy_gt(ua, DY_TWO)
                diff_hi = dy_sub_up(ua, DY_TWO)
                term = dy_mul_up(dy_mul_up(rad_w_iv[i][2], dy_pow_up(s_iv_list[i][2], L)), dy_mul_up(a_hi, diff_hi))
                M2 = dy_add_up(M2, term)
            end
        end
        d_big = BigInt(U) - BigInt(L)
        err_hi = dy_div_up(dy_mul_up(Dyadic(d_big * d_big, Int64(0)), M2), DY_EIGHT)
        if !dy_gt(g_min, err_hi)
            throw(CertRejectError("Stage 2 blocks_A Rolle C^2 failed at index " * string(b_idx)))
        end
    end

    function gB_lo_at(x::Int64)::Tuple{Bool,Dyadic}
        invR_x_lo = dy_pow_dn(invR_iv[1], x)
        xp1 = Dyadic(BigInt(x) + BigInt(1), Int64(0))
        xp2 = Dyadic(BigInt(x) + BigInt(2), Int64(0))
        sub_x_hi = dy_mul_up(R_iv[2], dy_add_up(DY_ONE, dy_mul_up(xp1, omR_iv[2])))
        j_term_lo = dy_gt(invR_x_lo, sub_x_hi) ? dy_div_dn(dy_mul_dn(gR_lo, dy_sub_dn(invR_x_lo, sub_x_hi)), xp2) : DY_ZERO
        pos_lo = dy_add_dn(R_iv[1], j_term_lo)
        s_hi = dy_mul_up(C_nu_hi, dy_pow_up(sq_iv[2], x))
        for i in 1:n_rad
            p_hi = is_at_R[i] ? DY_ONE : dy_pow_up(s_iv_list[i][2], x)
            s_hi = dy_add_up(s_hi, dy_mul_up(wb_hi[i], p_hi))
        end
        neg_hi = dy_mul_up(xp1, s_hi)
        if !dy_gt(pos_lo, neg_hi)
            return (false, DY_ZERO)
        end
        return (true, dy_sub_dn(pos_lo, neg_hi))
    end

    for (b_idx, (L, U)) in enumerate(blocks_B)
        okL, gL = gB_lo_at(L)
        if !okL
            throw(CertRejectError("Stage 3 blocks_B failed gB(L) at index " * string(b_idx)))
        end
        if L == U
            continue
        end
        okU, gU = gB_lo_at(U)
        if !okU
            throw(CertRejectError("Stage 3 blocks_B failed gB(U) at index " * string(b_idx)))
        end
        g_min = dy_cmp(gL, gU) <= 0 ? gL : gU
        Lp1 = Dyadic(BigInt(L) + BigInt(1), Int64(0))
        Up1_big = BigInt(U) + BigInt(1)
        Up1 = Dyadic(Up1_big, Int64(0))
        invR_U_hi = dy_pow_up(invR_iv[2], U)
        sub_U_lo = dy_mul_dn(R_iv[1], dy_add_dn(DY_ONE, dy_mul_dn(Up1, omR_iv[1])))
        Jtilde_U_hi = dy_div_up(dy_mul_up(gR_lo, dy_sub_up(invR_U_hi, sub_U_lo)), Dyadic(Up1_big * (Up1_big + BigInt(1)), Int64(0)))
        M2 = dy_mul_up(dy_mul_up(gamma_hi, dy_add_up(DY_TWO, dy_mul_up(Up1, gamma_hi))), Jtilde_U_hi)
        for i in 1:n_rad
            if is_at_R[i]
                continue
            end
            a_lo, a_hi = alpha_iv_list[i]
            la = dy_mul_dn(Lp1, a_lo)
            if dy_gt(DY_TWO, la)
                diff_hi = dy_sub_up(DY_TWO, la)
                term = dy_mul_up(dy_mul_up(wb_hi[i], dy_pow_up(s_iv_list[i][2], L)), dy_mul_up(a_hi, diff_hi))
                M2 = dy_add_up(M2, term)
            end
        end
        la_q = dy_mul_dn(Lp1, alpha_q_iv[1])
        if dy_gt(DY_TWO, la_q)
            diff_q_hi = dy_sub_up(DY_TWO, la_q)
            term_q = dy_mul_up(dy_mul_up(C_nu_hi, dy_pow_up(sq_iv[2], L)), dy_mul_up(alpha_q_iv[2], diff_q_hi))
            M2 = dy_add_up(M2, term_q)
        end
        d_big = BigInt(U) - BigInt(L)
        err_hi = dy_div_up(dy_mul_up(Dyadic(d_big * d_big, Int64(0)), M2), DY_EIGHT)
        if !dy_gt(g_min, err_hi)
            throw(CertRejectError("Stage 3 blocks_B Rolle C^2 failed at index " * string(b_idx)))
        end
    end

    return Dict{String,Any}(
        "status" => "CERTIFIED_PASS",
        "certified_c_exact" => string(numerator(c_frac)) * "/" * string(denominator(c_frac)),
        "certified_c_10dp" => fmt_rat_dp(c_frac, 10),
        "live_sota_beaten" => string(numerator(LIVE_SOTA_C68A_LB)) * "/" * string(denominator(LIVE_SOTA_C68A_LB)),
        "n_radial_atoms" => n_rad,
        "n_kernel_atoms" => n_ker,
        "k_cut" => k_cut,
        "k_A" => k_A,
        "k_B" => k_B,
        "n_blocks_A" => length(blocks_A),
        "n_blocks_B" => length(blocks_B),
    )
end

function run_negative_controls(valid_cert::Dict{String,Any})::Int
    tests = Tuple{String,Function}[
        ("NC01_dup_key_root", () -> verify_cert(load_strict_json("{\"a\": 1, \"a\": 2}"))),
        ("NC02_dup_key_nested", () -> verify_cert(load_strict_json("{\"parameters\": {\"c\": \"1/2\", \"c\": \"1/2\"}}"))),
        ("NC03_float_json", () -> verify_cert(load_strict_json("{\"x\": 0.5275503}"))),
        ("NC04_sci_float_json", () -> verify_cert(load_strict_json("{\"x\": 1E-5}"))),
        ("NC05_nan_json", () -> verify_cert(load_strict_json("{\"x\": NaN}"))),
        ("NC06_int64_overflow", function()
            c = deepcopy(valid_cert)
            c["parameters"]["k_A_tail"] = BigInt(1) << 63
            verify_cert(c)
        end),
        ("NC07_claimed_c_mismatch", function()
            c = deepcopy(valid_cert)
            c["claimed_lower_bound"] = "5275504/10000000"
            verify_cert(c)
        end),
        ("NC08_forged_higher_c", function()
            c = deepcopy(valid_cert)
            c_hi = BigInt(5276000) // BigInt(10000000)
            q_hi = c_hi * c_hi
            cs = string(numerator(c_hi)) * "/" * string(denominator(c_hi))
            c["claimed_lower_bound"] = cs
            c["parameters"]["c"] = cs
            c["radial_atoms"][1]["t"] = string(numerator(q_hi)) * "/" * string(denominator(q_hi))
            verify_cert(c)
        end),
        ("NC09_negative_weight", function()
            c = deepcopy(valid_cert)
            c["radial_atoms"][1]["w"] = "-1/1000"
            verify_cert(c)
        end),
        ("NC10_gap_blocks_A", function()
            c = deepcopy(valid_cert)
            deleteat!(c["blocks_A"], 11)
            verify_cert(c)
        end),
        ("NC11_gap_blocks_B", function()
            c = deepcopy(valid_cert)
            c["blocks_B"][end][2] = c["blocks_B"][end][2] - BigInt(1)
            verify_cert(c)
        end),
        ("NC12_overwide_rolle_A", function()
            c = deepcopy(valid_cert)
            L0 = c["blocks_A"][1][1]
            U1 = c["blocks_A"][201][2]
            newA = Any[Any[L0, U1]]
            append!(newA, c["blocks_A"][202:end])
            c["blocks_A"] = newA
            verify_cert(c)
        end),
        ("NC13_tail_A_too_small", function()
            c = deepcopy(valid_cert)
            new_end = c["blocks_A"][6][2]
            c["blocks_A"] = c["blocks_A"][1:6]
            c["parameters"]["k_A_tail"] = new_end + BigInt(1)
            verify_cert(c)
        end),
        ("NC14_tail_B_too_small", function()
            c = deepcopy(valid_cert)
            new_end = c["blocks_B"][6][2]
            c["blocks_B"] = c["blocks_B"][1:6]
            c["parameters"]["k_B_tail"] = new_end + BigInt(1)
            verify_cert(c)
        end),
    ]
    passed = 0
    for (name, fn) in tests
        rejected = false
        try
            fn()
        catch e
            if e isa CertRejectError
                rejected = true
            else
                rethrow(e)
            end
        end
        if !rejected
            throw(CertRejectError("Negative control failed to reject: " * name))
        end
        passed += 1
    end
    return passed
end

function main()
    t0 = Base.time_ns()
    cert_path = length(ARGS) >= 1 && !startswith(ARGS[1], "--") ? ARGS[1] : joinpath(@__DIR__, "c68a_lb_cert.json")
    run_ncs = !("--no-nc" in ARGS)
    raw = read(cert_path, String)
    cert = load_strict_json(raw)
    res = verify_cert(cert)
    t_cert_ms = div(Base.time_ns() - t0, UInt64(1000000))
    println("{")
    println("  \"status\": \"", res["status"], "\",")
    println("  \"certified_c_exact\": \"", res["certified_c_exact"], "\",")
    println("  \"certified_c_10dp\": \"", res["certified_c_10dp"], "\",")
    println("  \"live_sota_beaten\": \"", res["live_sota_beaten"], "\",")
    println("  \"n_radial_atoms\": ", res["n_radial_atoms"], ",")
    println("  \"n_kernel_atoms\": ", res["n_kernel_atoms"], ",")
    println("  \"k_cut\": ", res["k_cut"], ",")
    println("  \"k_A\": ", res["k_A"], ",")
    println("  \"k_B\": ", res["k_B"], ",")
    println("  \"n_blocks_A\": ", res["n_blocks_A"], ",")
    println("  \"n_blocks_B\": ", res["n_blocks_B"], ",")
    println("  \"cert_verify_ms\": ", t_cert_ms, run_ncs ? "," : "")
    if run_ncs
        t1 = Base.time_ns()
        n_nc = run_negative_controls(cert)
        t_nc_ms = div(Base.time_ns() - t1, UInt64(1000000))
        println("  \"negative_controls_rejected\": \"", n_nc, "/", n_nc, "\",")
        println("  \"nc_ms\": ", t_nc_ms)
    end
    println("}")
end

try
    main()
catch e
    if e isa CertRejectError
        println(stderr, "REJECTED: ", e.msg)
        exit(1)
    else
        rethrow(e)
    end
end
