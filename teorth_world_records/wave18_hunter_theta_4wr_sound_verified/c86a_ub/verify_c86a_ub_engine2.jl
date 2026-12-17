#!/usr/bin/env julia
#=
Engine 2 Independent Zero-Float Pure-Stdlib Verifier for C_86a Upper Bound
(Schur-Siegel-Smyth Trace Constant).

Zero external packages, zero using/import, zero Float16/Float32/Float64,
zero BigFloat/setrounding, zero @assert, zero hardcoded OS paths.
Uses ONLY Julia Core/Base BigInt, Rational{BigInt}, and exact isqrt(BigInt).

Unconditionally certifies Smith [Smi24] Proposition 5.15 / Theorem 1.5:
  - Layer A: exact Rational{BigInt} measure, live SOTA gate strictly beating
    [NW2026-86aC] = 18054617859/10000000000, slope-jump moment identities,
    sum(b_j deg(Q_j)) < m, and Rabin F_p[x] irreducibility of all 27 polynomials.
  - Layer B: exact Weierstrass-Durand-Kerner / Gershgorin disjoint root disks +
    128-bit outward-rounded multipole certification of int log|Q_j| dmu > 0.
  - Layer C: 128-bit outward-rounded 3-level Taylor (mu + certified polynomial roots) +
    Abel-summed near-field + exact near-root bounds + quadratic vertex certification
    of f(x) > 0 on all active cells.
  - 14 built-in adversarial negative controls.
=#

const PREC = 128
const UNIT = BigInt(1) << PREC
const UNIT2 = UNIT * UNIT
const MPZ = Base.GMP.MPZ
const LIVE_SOTA_NUM = BigInt(18054617859)
const LIVE_SOTA_DEN = BigInt(10000000000)
const LIVE_SOTA = LIVE_SOTA_NUM // LIVE_SOTA_DEN
const MAX_INT_BITS = 512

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

function parse_exact_bigint_json(val::Any, label::String)::BigInt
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
# 160-Bit Outward-Rounded Pure-BigInt Interval Arithmetic
# ---------------------------------------------------------------------------
struct Ival
    lo::BigInt
    hi::BigInt
end

@inline ceil_div(a::BigInt, b::BigInt)::BigInt = cld(a, b)
@inline iv_from_int(n::Integer)::Ival = (v = BigInt(n) * UNIT; Ival(v, v))

function iv_from_frac(num::BigInt, den::BigInt)::Ival
    req(den > 0, "iv_from_frac: nonpositive denom")
    n = num * UNIT
    return Ival(fld(n, den), cld(n, den))
end
@inline iv_from_frac(num::Integer, den::Integer)::Ival = iv_from_frac(BigInt(num), BigInt(den))
@inline iv_from_rat(r::Rational{BigInt})::Ival = iv_from_frac(numerator(r), denominator(r))

@inline iv_add(a::Ival, b::Ival)::Ival = Ival(a.lo + b.lo, a.hi + b.hi)
@inline iv_sub(a::Ival, b::Ival)::Ival = Ival(a.lo - b.hi, a.hi - b.lo)
@inline iv_neg(a::Ival)::Ival = Ival(-a.hi, -a.lo)

@inline function _rshift_floor!(x::BigInt)::BigInt
    MPZ.fdiv_q_2exp!(x, x, PREC)
    return x
end

@inline function _rshift_ceil!(x::BigInt)::BigInt
    MPZ.neg!(x)
    MPZ.fdiv_q_2exp!(x, x, PREC)
    MPZ.neg!(x)
    return x
end

function iv_mul(a::Ival, b::Ival)::Ival
    alo = a.lo; ahi = a.hi; blo = b.lo; bhi = b.hi
    lo = BigInt()
    hi = BigInt()
    if alo == ahi && blo == bhi
        MPZ.mul!(lo, alo, blo)
        MPZ.set!(hi, lo)
        _rshift_floor!(lo)
        _rshift_ceil!(hi)
        return Ival(lo, hi)
    end
    if alo >= 0
        if blo >= 0
            MPZ.mul!(lo, alo, blo)
            MPZ.mul!(hi, ahi, bhi)
        elseif bhi <= 0
            MPZ.mul!(lo, ahi, blo)
            MPZ.mul!(hi, alo, bhi)
        else
            MPZ.mul!(lo, ahi, blo)
            MPZ.mul!(hi, ahi, bhi)
        end
    elseif ahi <= 0
        if blo >= 0
            MPZ.mul!(lo, alo, bhi)
            MPZ.mul!(hi, ahi, blo)
        elseif bhi <= 0
            MPZ.mul!(lo, ahi, bhi)
            MPZ.mul!(hi, alo, blo)
        else
            MPZ.mul!(lo, alo, bhi)
            MPZ.mul!(hi, alo, blo)
        end
    else
        if blo >= 0
            MPZ.mul!(lo, alo, bhi)
            MPZ.mul!(hi, ahi, bhi)
        elseif bhi <= 0
            MPZ.mul!(lo, ahi, blo)
            MPZ.mul!(hi, alo, blo)
        else
            MPZ.mul!(lo, alo, bhi)
            t1 = ahi * blo
            if t1 < lo
                MPZ.set!(lo, t1)
            end
            MPZ.mul!(hi, alo, blo)
            t2 = ahi * bhi
            if t2 > hi
                MPZ.set!(hi, t2)
            end
        end
    end
    _rshift_floor!(lo)
    _rshift_ceil!(hi)
    return Ival(lo, hi)
end

@inline function iv_scale_int(a::Ival, k::Integer)::Ival
    lo = BigInt()
    hi = BigInt()
    if k >= 0
        MPZ.mul_si!(lo, a.lo, k)
        MPZ.mul_si!(hi, a.hi, k)
    else
        MPZ.mul_si!(lo, a.hi, k)
        MPZ.mul_si!(hi, a.lo, k)
    end
    return Ival(lo, hi)
end

function iv_sqr(a::Ival)::Ival
    alo = a.lo; ahi = a.hi
    lo = BigInt()
    hi = BigInt()
    if alo >= 0
        MPZ.mul!(lo, alo, alo)
        MPZ.mul!(hi, ahi, ahi)
        _rshift_floor!(lo)
        _rshift_ceil!(hi)
        return Ival(lo, hi)
    elseif ahi <= 0
        MPZ.mul!(lo, ahi, ahi)
        MPZ.mul!(hi, alo, alo)
        _rshift_floor!(lo)
        _rshift_ceil!(hi)
        return Ival(lo, hi)
    else
        m = (-alo > ahi) ? (-alo) : ahi
        MPZ.mul!(hi, m, m)
        _rshift_ceil!(hi)
        return Ival(BigInt(0), hi)
    end
end

function iv_abs(a::Ival)::Ival
    a.lo >= 0 && return a
    a.hi <= 0 && return Ival(-a.hi, -a.lo)
    return Ival(BigInt(0), (-a.lo > a.hi) ? (-a.lo) : a.hi)
end

function iv_div(a::Ival, b::Ival)::Ival
    req(b.lo > 0 || b.hi < 0, "iv_div: denominator interval contains zero")
    inv_lo = BigInt()
    inv_hi = BigInt()
    if b.lo > 0
        MPZ.fdiv_q!(inv_lo, UNIT2, b.hi)
        MPZ.cdiv_q!(inv_hi, UNIT2, b.lo)
    else
        p_lo = -b.hi
        p_hi = -b.lo
        MPZ.cdiv_q!(inv_lo, UNIT2, p_lo)
        MPZ.neg!(inv_lo)
        MPZ.fdiv_q!(inv_hi, UNIT2, p_hi)
        MPZ.neg!(inv_hi)
    end
    return iv_mul(a, Ival(inv_lo, inv_hi))
end

function iv_sqrt_nonneg(a::Ival)::Ival
    req(a.lo >= 0, "iv_sqrt_nonneg: negative lower bound")
    s_lo = isqrt(a.lo << PREC)
    t_hi = a.hi << PREC
    s_hi = isqrt(t_hi)
    if s_hi * s_hi < t_hi
        s_hi += BigInt(1)
    end
    return Ival(s_lo, s_hi)
end

@inline iv_contains_zero(a::Ival)::Bool = (a.lo <= 0 && a.hi >= 0)

const IV_ZERO = Ival(BigInt(0), BigInt(0))
const IV_ONE = Ival(UNIT, UNIT)
const IV_TWO = Ival(BigInt(2) * UNIT, BigInt(2) * UNIT)
const IV_HALF = Ival(UNIT >> 1, UNIT >> 1)
const IV_QUARTER = Ival(UNIT >> 2, UNIT >> 2)
const IV_3HALF = Ival((BigInt(3) * UNIT) >> 1, (BigInt(3) * UNIT) >> 1)
const IV_THREE = Ival(BigInt(3) * UNIT, BigInt(3) * UNIT)

# ---------------------------------------------------------------------------
# Pure-BigInt 128-Bit Outward-Rounded log (64-entry table) and atan2
# ---------------------------------------------------------------------------
function unit_log_ratio_exact(a::BigInt, b::BigInt)::Ival
    req(b > 0 && b <= a && a <= BigInt(2) * b, "unit_log_ratio_exact: out of [1, 2]")
    a == b && return IV_ZERO
    lo = fld((a - b) * UNIT, a + b)
    hi = cld((a - b) * UNIT, a + b)
    step_lo = (lo * lo) >> PREC
    step_hi = -((-(hi * hi)) >> PREC)
    acc_lo = BigInt(0)
    acc_hi = BigInt(0)
    for j in 0:43
        d = BigInt(2 * j + 1)
        acc_lo += fld(lo, d)
        acc_hi += cld(hi, d)
        lo = (lo * step_lo) >> PREC
        hi = -((-(hi * step_hi)) >> PREC)
    end
    tail = cld(BigInt(2) * hi * UNIT, BigInt(89) * (UNIT - step_hi))
    return Ival(BigInt(2) * acc_lo, BigInt(2) * acc_hi + tail)
end

const LOG_TAB = Ival[unit_log_ratio_exact(BigInt(64 + m), BigInt(64)) for m in 0:64]
const LOG2_IV = LOG_TAB[65]

struct LogScratch
    u::BigInt
    v::BigInt
    diff::BigInt
    tot::BigInt
    num::BigInt
    lo::BigInt
    hi::BigInt
    slo::BigInt
    shi::BigInt
    alo::BigInt
    ahi::BigInt
    tmp::BigInt
    den::BigInt
end

const _LS = LogScratch(BigInt(), BigInt(), BigInt(), BigInt(), BigInt(), BigInt(), BigInt(), BigInt(), BigInt(), BigInt(), BigInt(), BigInt(), BigInt())
const _LOG_D = BigInt[BigInt(2 * j + 1) for j in 0:8]

function unit_log_ratio(a::BigInt, b::BigInt)::Ival
    req(b > 0 && b <= a && a <= BigInt(2) * b, "unit_log_ratio: out of [1, 2]")
    a == b && return IV_ZERO
    s = _LS
    # m = fld(128*a + b, 2*b) - 64
    MPZ.mul_2exp!(s.num, a, 7)
    MPZ.add!(s.num, b)
    MPZ.mul_2exp!(s.den, b, 1)
    MPZ.fdiv_q!(s.tmp, s.num, s.den)
    m = Int(s.tmp) - 64
    if m < 0
        m = 0
    elseif m > 64
        m = 64
    end
    MPZ.mul_2exp!(s.u, a, 6)
    MPZ.mul_ui!(s.v, b, UInt(64 + m))
    base = LOG_TAB[m + 1]
    s.u == s.v && return base
    if s.u > s.v
        sgn = 1
        MPZ.sub!(s.diff, s.u, s.v)
    else
        sgn = -1
        MPZ.sub!(s.diff, s.v, s.u)
    end
    MPZ.add!(s.tot, s.u, s.v)
    MPZ.mul_2exp!(s.tmp, s.diff, 8)
    req(s.tmp <= s.tot, "unit_log_ratio: table reduction bound failed")

    MPZ.mul_2exp!(s.num, s.diff, PREC)
    MPZ.fdiv_q!(s.lo, s.num, s.tot)
    MPZ.cdiv_q!(s.hi, s.num, s.tot)
    MPZ.mul!(s.slo, s.lo, s.lo)
    _rshift_floor!(s.slo)
    MPZ.mul!(s.shi, s.hi, s.hi)
    _rshift_ceil!(s.shi)

    MPZ.set_ui!(s.alo, UInt(0))
    MPZ.set_ui!(s.ahi, UInt(0))
    for j in 1:9
        d = _LOG_D[j]
        MPZ.fdiv_q!(s.tmp, s.lo, d)
        MPZ.add!(s.alo, s.tmp)
        MPZ.cdiv_q!(s.tmp, s.hi, d)
        MPZ.add!(s.ahi, s.tmp)
        MPZ.mul!(s.lo, s.lo, s.slo)
        _rshift_floor!(s.lo)
        MPZ.mul!(s.hi, s.hi, s.shi)
        _rshift_ceil!(s.hi)
    end
    # tail = cld(2 * hi * UNIT, 19 * (UNIT - step_hi))
    MPZ.mul_2exp!(s.num, s.hi, PREC + 1)
    MPZ.sub!(s.tmp, UNIT, s.shi)
    MPZ.mul_ui!(s.den, s.tmp, UInt(19))
    MPZ.cdiv_q!(s.tmp, s.num, s.den)

    MPZ.mul_2exp!(s.alo, s.alo, 1)
    MPZ.mul_2exp!(s.ahi, s.ahi, 1)
    MPZ.add!(s.ahi, s.tmp)

    out_lo = BigInt()
    out_hi = BigInt()
    if sgn > 0
        MPZ.add!(out_lo, base.lo, s.alo)
        MPZ.add!(out_hi, base.hi, s.ahi)
    else
        MPZ.sub!(out_lo, base.lo, s.ahi)
        MPZ.sub!(out_hi, base.hi, s.alo)
    end
    return Ival(out_lo, out_hi)
end

function log_point_pos(val::BigInt)::Ival
    req(val > 0, "log_point_pos: nonpositive argument")
    a = val
    b = UNIT
    k = bitlen(a) - (PREC + 1)
    if k < 0
        a = a << (-k)
    elseif k > 0
        b = b << k
    end
    if a < b
        a = a << 1
        k -= 1
    end
    r = unit_log_ratio(a, b)
    kb = BigInt(k)
    return k >= 0 ? Ival(r.lo + kb * LOG2_IV.lo, r.hi + kb * LOG2_IV.hi) : Ival(r.lo + kb * LOG2_IV.hi, r.hi + kb * LOG2_IV.lo)
end

function iv_log_pos(a::Ival)::Ival
    req(a.lo > 0, "iv_log_pos: nonpositive lower bound")
    r_lo = log_point_pos(a.lo)
    a.hi == a.lo && return r_lo
    da = a.hi - a.lo
    if (da << 40) <= a.lo
        return Ival(r_lo.lo, r_lo.hi + cld(da * UNIT, a.lo))
    end
    return Ival(r_lo.lo, log_point_pos(a.hi).hi)
end

function atan_small_iv(s_iv::Ival)::Ival
    req(s_iv.lo >= 0 && s_iv.lo <= s_iv.hi && s_iv.hi <= (UNIT >> 2), "atan_small_iv: out of [0, 1/4]")
    s_iv.hi == 0 && return IV_ZERO
    s2 = iv_sqr(s_iv)
    p = s_iv
    acc_lo = BigInt(0)
    acc_hi = BigInt(0)
    for k in 0:39
        d = BigInt(2 * k + 1)
        if (k & 1) == 0
            acc_lo += fld(p.lo, d)
            acc_hi += cld(p.hi, d)
        else
            acc_lo -= cld(p.hi, d)
            acc_hi -= fld(p.lo, d)
        end
        p = iv_mul(p, s2)
    end
    acc_hi += cld(p.hi, BigInt(81))
    return Ival(acc_lo, acc_hi)
end

function halve_atan_point(v::BigInt)::Ival
    v_iv = Ival(v, v)
    den = iv_add(IV_ONE, iv_sqrt_nonneg(iv_add(IV_ONE, iv_sqr(v_iv))))
    return iv_div(v_iv, den)
end

function atan_unit_iv(t_iv::Ival)::Ival
    req(t_iv.lo >= 0 && t_iv.lo <= t_iv.hi && t_iv.hi <= UNIT, "atan_unit_iv: out of [0, 1]")
    t_iv.hi == 0 && return IV_ZERO
    s_lo1 = halve_atan_point(t_iv.lo)
    s_lo2 = halve_atan_point(s_lo1.lo)
    s_hi1 = halve_atan_point(t_iv.hi)
    s_hi2 = halve_atan_point(s_hi1.hi)
    return Ival(atan_small_iv(s_lo2).lo * BigInt(4), atan_small_iv(s_hi2).hi * BigInt(4))
end

const PI_IV = iv_sub(
    iv_scale_int(atan_small_iv(iv_from_frac(1, 5)), 16),
    iv_scale_int(atan_small_iv(iv_from_frac(1, 239)), 4),
)
const HALF_PI_IV = Ival(PI_IV.lo >> 1, -((-PI_IV.hi) >> 1))

function atan2_point_pos_y(y_val::BigInt, x_val::BigInt)::Ival
    req(y_val > 0, "atan2_point_pos_y: y <= 0")
    x_val == 0 && return HALF_PI_IV
    if x_val > 0
        if y_val <= x_val
            return atan_unit_iv(iv_from_frac(y_val, x_val))
        end
        return iv_sub(HALF_PI_IV, atan_unit_iv(iv_from_frac(x_val, y_val)))
    end
    ax = -x_val
    if y_val <= ax
        return iv_sub(PI_IV, atan_unit_iv(iv_from_frac(y_val, ax)))
    end
    return iv_add(HALF_PI_IV, atan_unit_iv(iv_from_frac(ax, y_val)))
end

function iv_atan2_pos_y(y_iv::Ival, x_iv::Ival)::Ival
    req(y_iv.lo > 0, "iv_atan2_pos_y: y not strictly positive")
    if x_iv.lo >= 0
        return Ival(atan2_point_pos_y(y_iv.lo, x_iv.hi).lo, atan2_point_pos_y(y_iv.hi, x_iv.lo).hi)
    elseif x_iv.hi <= 0
        return Ival(atan2_point_pos_y(y_iv.hi, x_iv.hi).lo, atan2_point_pos_y(y_iv.lo, x_iv.lo).hi)
    else
        return Ival(atan2_point_pos_y(y_iv.lo, x_iv.hi).lo, atan2_point_pos_y(y_iv.lo, x_iv.lo).hi)
    end
end

# ---------------------------------------------------------------------------
# Kernel Functions G(u), G'(u), G_complex(dx, y)
# ---------------------------------------------------------------------------
function iv_G_real(u::Ival)::Ival
    (u.lo == 0 && u.hi == 0) && return IV_ZERO
    if iv_contains_zero(u)
        umax = (-u.lo > u.hi) ? (-u.lo) : u.hi
        req(umax <= BigInt(2) * UNIT, "iv_G_real: zero-containing interval too wide")
        g_umax = iv_G_real(Ival(umax, umax))
        return Ival(g_umax.lo, BigInt(0))
    end
    au = iv_abs(u)
    return iv_mul(iv_mul(IV_HALF, iv_sqr(u)), iv_sub(iv_log_pos(au), IV_3HALF))
end

function iv_G_prime_real(u::Ival)::Ival
    (u.lo == 0 && u.hi == 0) && return IV_ZERO
    if iv_contains_zero(u)
        umax = (-u.lo > u.hi) ? (-u.lo) : u.hi
        req(umax <= fld(UNIT, BigInt(3)), "iv_G_prime_real: zero-containing interval too wide")
        um_iv = Ival(umax, umax)
        bnd = iv_mul(um_iv, iv_sub(IV_ONE, iv_log_pos(um_iv)))
        return Ival(-bnd.hi, bnd.hi)
    end
    au = iv_abs(u)
    return iv_mul(u, iv_sub(iv_log_pos(au), IV_ONE))
end

function iv_G_complex(dx::Ival, y::Ival)::Ival
    req(y.lo > 0, "iv_G_complex: y must be strictly positive")
    dx2 = iv_sqr(dx)
    y2 = iv_sqr(y)
    r2 = iv_add(dx2, y2)
    t1 = iv_mul(iv_mul(IV_QUARTER, iv_sub(dx2, y2)), iv_sub(iv_log_pos(r2), IV_THREE))
    t2 = iv_mul(iv_mul(dx, y), iv_atan2_pos_y(y, dx))
    return iv_sub(t1, t2)
end

# ---------------------------------------------------------------------------
# Pure-Integer Rabin Irreducibility Test over F_p[x]
# ---------------------------------------------------------------------------
function is_prime_int(n::Int)::Bool
    n < 2 && return false
    d = 2
    while d * d <= n
        n % d == 0 && return false
        d += 1
    end
    return true
end

function prime_factors_int(n::Int)::Vector{Int}
    out = Int[]
    d = 2
    m = n
    while d * d <= m
        if m % d == 0
            push!(out, d)
            while m % d == 0
                m = div(m, d)
            end
        end
        d += 1
    end
    m > 1 && push!(out, m)
    return out
end

function fp_mod(a::Vector{Int}, p::Int)::Vector{Int}
    out = Int[mod(c, p) for c in a]
    while !isempty(out) && out[end] == 0
        pop!(out)
    end
    return out
end

function fp_mul(a::Vector{Int}, b::Vector{Int}, p::Int)::Vector{Int}
    (isempty(a) || isempty(b)) && return Int[]
    out = zeros(Int, length(a) + length(b) - 1)
    for i in 1:length(a)
        ai = a[i]
        ai == 0 && continue
        for j in 1:length(b)
            out[i + j - 1] = mod(out[i + j - 1] + ai * b[j], p)
        end
    end
    return fp_mod(out, p)
end

function fp_rem(a_in::Vector{Int}, b_in::Vector{Int}, p::Int)::Vector{Int}
    a = fp_mod(a_in, p)
    b = fp_mod(b_in, p)
    req(!isempty(b), "fp_rem: division by zero poly")
    inv_lc = powermod(b[end], p - 2, p)
    db = length(b) - 1
    while length(a) - 1 >= db
        coef = mod(a[end] * inv_lc, p)
        sh = length(a) - 1 - db
        for i in 1:(db + 1)
            a[sh + i] = mod(a[sh + i] - coef * b[i], p)
        end
        while !isempty(a) && a[end] == 0
            pop!(a)
        end
    end
    return a
end

function fp_gcd(a_in::Vector{Int}, b_in::Vector{Int}, p::Int)::Vector{Int}
    a = fp_mod(a_in, p)
    b = fp_mod(b_in, p)
    while !isempty(b)
        a, b = b, fp_rem(a, b, p)
    end
    if !isempty(a)
        inv_lc = powermod(a[end], p - 2, p)
        a = Int[mod(c * inv_lc, p) for c in a]
    end
    return a
end

function fp_pow(base::Vector{Int}, exp::Int, mod_poly::Vector{Int}, p::Int)::Vector{Int}
    res = Int[1]
    b = fp_rem(base, mod_poly, p)
    e = exp
    while e > 0
        if (e & 1) == 1
            res = fp_rem(fp_mul(res, b, p), mod_poly, p)
        end
        b = fp_rem(fp_mul(b, b, p), mod_poly, p)
        e >>= 1
    end
    return res
end

function verify_irred_rabin(coeffs::Vector{BigInt}, p::Int)
    req(is_prime_int(p) && p <= 100000, "Invalid inert prime")
    d = length(coeffs) - 1
    req(d >= 1, "Polynomial degree < 1")
    req(mod(coeffs[end], BigInt(p)) != 0, "Inert prime divides leading coefficient")
    f = fp_mod(Int[Int(mod(c, BigInt(p))) for c in coeffs], p)
    req(length(f) - 1 == d, "Degree dropped mod p")
    d == 1 && return nothing
    pfs = prime_factors_int(d)
    step_set = Set{Int}([d])
    for q in pfs
        push!(step_set, div(d, q))
    end
    steps = sort!(collect(step_set))
    xp = Int[0, 1]
    cur = 0
    for st in steps
        while cur < st
            xp = fp_pow(xp, p, f, p)
            cur += 1
        end
        diff = copy(xp)
        while length(diff) < 2
            push!(diff, 0)
        end
        diff[2] = mod(diff[2] - 1, p)
        diff = fp_mod(diff, p)
        if st < d
            g = fp_gcd(diff, f, p)
            req(length(g) == 1, "Rabin irreducibility failed at proper divisor step")
        else
            req(isempty(diff), "Rabin irreducibility failed x^(p^d) != x")
        end
    end
    return nothing
end

# ---------------------------------------------------------------------------
# Layer A: Exact Rational Measure, Live SOTA Gate, & Rabin Irreducibility
# ---------------------------------------------------------------------------
struct LayerAData
    edges::Vector{Rational{BigInt}}
    dens::Vector{Rational{BigInt}}
    polys::Vector{Vector{BigInt}}
    poly_roots_raw::Vector{Vector{Tuple{BigInt, BigInt}}}
    root_scale_bits::Int
    b::Vector{Rational{BigInt}}
    m::Rational{BigInt}
    T::Rational{BigInt}
    bound::Rational{BigInt}
    deg_sum::Rational{BigInt}
    slopes::Vector{Rational{BigInt}}
    slope_jumps::Vector{Rational{BigInt}}
end

function verify_layer_a(cert::Dict{String, Any})::LayerAData
    for k in ("schema", "claimed_bound_exact", "knot_scale_bits", "dens_scale_bits",
              "root_scale_bits", "knot_ints", "dens_ints", "b_ints", "polynomials")
        req(haskey(cert, k), "Missing required top-level key '" * k * "'")
    end
    req(cert["schema"] == "teorth_c86a_ub_smith_pwlinear_v1", "Unexpected schema")

    bits_k = parse_exact_int(cert["knot_scale_bits"], "knot_scale_bits")
    bits_d = parse_exact_int(cert["dens_scale_bits"], "dens_scale_bits")
    bits_r = parse_exact_int(cert["root_scale_bits"], "root_scale_bits")
    req(1 <= bits_k <= 64 && 1 <= bits_d <= 128 && 32 <= bits_r <= 160, "Scale bits out of range")
    sc_k = BigInt(1) << bits_k
    sc_d = BigInt(1) << bits_d

    raw_knots = cert["knot_ints"]
    raw_dens = cert["dens_ints"]
    raw_b = cert["b_ints"]
    raw_polys = cert["polynomials"]
    req(raw_knots isa Vector{Any} && raw_dens isa Vector{Any}, "knot_ints/dens_ints must be lists")
    req(length(raw_knots) == length(raw_dens) && length(raw_knots) >= 3, "Invalid knot/density lengths")
    req(raw_polys isa Vector{Any} && raw_b isa Vector{Any}, "polynomials/b_ints must be lists")
    req(length(raw_polys) == length(raw_b) && length(raw_polys) >= 1, "Invalid polynomial/weight lengths")

    n_knots = length(raw_knots)
    knots = BigInt[parse_int_str(x, "knot_ints") for x in raw_knots::Vector{Any}]
    dens_i = BigInt[parse_int_str(x, "dens_ints") for x in raw_dens::Vector{Any}]
    b_i = BigInt[parse_int_str(x, "b_ints") for x in raw_b::Vector{Any}]
    declared_bound = parse_exact_rat(cert["claimed_bound_exact"], "claimed_bound_exact")

    req(knots[1] > 0, "Leftmost knot must be strictly positive")
    for i in 1:(n_knots - 1)
        req(knots[i + 1] > knots[i], "Knots not strictly increasing")
    end
    req(dens_i[1] == 0 && dens_i[end] == 0, "Boundary densities must be zero")
    has_pos = false
    for dv in dens_i
        req(dv >= 0, "Negative nodal density")
        if dv > 0
            has_pos = true
        end
    end
    req(has_pos, "All nodal densities are zero")

    edges = Rational{BigInt}[k // sc_k for k in knots]
    dens = Rational{BigInt}[d // sc_d for d in dens_i]
    b_weights = Rational{BigInt}[b // sc_d for b in b_i]

    m = BigInt(0) // BigInt(1)
    T = BigInt(0) // BigInt(1)
    for i in 1:(n_knots - 1)
        a = edges[i]
        c = edges[i + 1]
        hi = c - a
        rL = dens[i]
        rR = dens[i + 1]
        m += hi * (rL + rR) // BigInt(2)
        T += hi * ((BigInt(2) * a + c) * rL + (a + BigInt(2) * c) * rR) // BigInt(6)
    end
    req(m > 0, "Total mass m <= 0")

    actual_bound = T / m
    req(actual_bound == declared_bound, "Declared bound != exact T/m")
    # EXPLICIT LIVE SOTA GATE: strictly beat [NW2026-86aC] = 18054617859/10000000000
    req(actual_bound < LIVE_SOTA, "Live SOTA gate failed: T/m >= LIVE_SOTA")

    polys = Vector{BigInt}[]
    poly_roots_raw = Vector{Tuple{BigInt, BigInt}}[]
    seen_polys = Set{Vector{BigInt}}()
    deg_sum = BigInt(0) // BigInt(1)

    for (j, entry_any) in enumerate(raw_polys::Vector{Any})
        req(entry_any isa Dict{String, Any}, "polynomial entry must be object")
        entry = entry_any::Dict{String, Any}
        for pk in ("coeffs", "inert_prime", "roots_dyadic")
            req(haskey(entry, pk), "polynomial entry missing '" * pk * "'")
        end
        raw_c = entry["coeffs"]
        req(raw_c isa Vector{Any} && length(raw_c) >= 2, "polynomial degree < 1")
        coeffs = BigInt[parse_exact_bigint_json(cv, "poly.c") for cv in raw_c::Vector{Any}]
        req(coeffs[end] > 0, "polynomial leading coeff <= 0")
        g = BigInt(0)
        for cv in coeffs
            g = gcd(g, abs(cv))
        end
        req(g == 1, "polynomial not primitive")
        req(!(coeffs in seen_polys), "duplicate polynomial")
        push!(seen_polys, coeffs)

        p_in = parse_exact_int(entry["inert_prime"], "poly.inert_prime")
        verify_irred_rabin(coeffs, p_in)

        bj = b_weights[j]
        req(bj > 0, "b[j] <= 0")
        deg_sum += bj * BigInt(length(coeffs) - 1)

        r_raw = entry["roots_dyadic"]
        req(r_raw isa Vector{Any} && length(r_raw) == length(coeffs) - 1, "poly root count mismatch")
        roots_j = Tuple{BigInt, BigInt}[]
        for pair_any in r_raw::Vector{Any}
            req(pair_any isa Vector{Any} && length(pair_any) == 2, "root pair malformed")
            pair = pair_any::Vector{Any}
            push!(roots_j, (parse_int_str(pair[1], "root.re"), parse_int_str(pair[2], "root.im")))
        end
        push!(polys, coeffs)
        push!(poly_roots_raw, roots_j)
    end
    req(deg_sum < m, "Degree sum sum(b_j deg(Q_j)) >= m")

    n_cells = n_knots - 1
    slopes = Rational{BigInt}[(dens[i + 1] - dens[i]) / (edges[i + 1] - edges[i]) for i in 1:n_cells]
    slope_jumps = Vector{Rational{BigInt}}(undef, n_knots)
    slope_jumps[1] = slopes[1]
    for i in 2:n_cells
        slope_jumps[i] = slopes[i] - slopes[i - 1]
    end
    slope_jumps[n_knots] = -slopes[n_cells]

    s0 = BigInt(0) // BigInt(1)
    s1 = BigInt(0) // BigInt(1)
    s2 = BigInt(0) // BigInt(1)
    for i in 1:n_knots
        s0 += slope_jumps[i]
        s1 += slope_jumps[i] * edges[i]
        s2 += slope_jumps[i] * edges[i] * edges[i]
    end
    req(s0 == 0 && s1 == 0 && s2 == BigInt(2) * m, "Slope-jump moment identity failed")

    return LayerAData(edges, dens, polys, poly_roots_raw, bits_r, b_weights, m, T, actual_bound, deg_sum, slopes, slope_jumps)
end

# ---------------------------------------------------------------------------
# Layer B: Exact Gershgorin Root Certification & int log|Q_j| dmu > 0
# ---------------------------------------------------------------------------
function certify_poly_roots_gershgorin(coeffs::Vector{BigInt}, roots_raw::Vector{Tuple{BigInt, BigInt}}, root_bits::Int)
    d = length(coeffs) - 1
    sc = BigInt(1) << root_bits
    lc = coeffs[end]
    z_fracs = Tuple{Rational{BigInt}, Rational{BigInt}}[(ur // sc, ui // sc) for (ur, ui) in roots_raw]

    rad2_list = Vector{Rational{BigInt}}(undef, d)
    rad_unit_list = Vector{BigInt}(undef, d)
    uu = UNIT * UNIT
    for k in 1:d
        zkr, zki = z_fracs[k]
        qr = BigInt(0) // BigInt(1)
        qi = BigInt(0) // BigInt(1)
        for idx in length(coeffs):-1:1
            c = coeffs[idx]
            nqr = qr * zkr - qi * zki + c
            nqi = qr * zki + qi * zkr
            qr, qi = nqr, nqi
        end
        num2 = qr * qr + qi * qi
        den2 = (lc * lc) // BigInt(1)
        for l in 1:d
            l == k && continue
            dr = zkr - z_fracs[l][1]
            di = zki - z_fracs[l][2]
            dist2 = dr * dr + di * di
            req(dist2 > 0, "Duplicate root center in Gershgorin certificate")
            den2 *= dist2
        end
        rk2 = (BigInt(d * d) // BigInt(1)) * num2 / den2
        rad2_list[k] = rk2
        scaled_r2_ceil = cld(numerator(rk2) * uu, denominator(rk2))
        ru = isqrt(scaled_r2_ceil)
        if ru * ru < scaled_r2_ceil
            ru += BigInt(1)
        end
        rad_unit_list[k] = ru
    end

    for k in 1:d
        for l in (k + 1):d
            dr = z_fracs[k][1] - z_fracs[l][1]
            di = z_fracs[k][2] - z_fracs[l][2]
            dist2 = dr * dr + di * di
            diff = dist2 - rad2_list[k] - rad2_list[l]
            req(diff > 0 && BigInt(4) * rad2_list[k] * rad2_list[l] < diff * diff,
                "Gershgorin root disks are NOT disjoint")
        end
    end

    real_ivs = Ival[]
    upper_ivs = Tuple{Ival, Ival}[]
    used = falses(d)
    for k in 1:d
        used[k] && continue
        ur, ui = roots_raw[k]
        ru = rad_unit_list[k]
        re_c = iv_from_frac(ur, sc)
        re_iv = Ival(re_c.lo - ru, re_c.hi + ru)
        if ui == 0
            push!(real_ivs, re_iv)
            used[k] = true
        else
            partner = 0
            for l in (k + 1):d
                if !used[l] && roots_raw[l][1] == ur && roots_raw[l][2] == -ui
                    partner = l
                    break
                end
            end
            req(partner > 0, "Non-real root missing exact conjugate partner")
            ru_max = ru >= rad_unit_list[partner] ? ru : rad_unit_list[partner]
            re_iv_h = Ival(re_c.lo - ru_max, re_c.hi + ru_max)
            im_c = iv_from_frac(abs(ui), sc)
            im_iv_h = Ival(im_c.lo - ru_max, im_c.hi + ru_max)
            req(im_iv_h.lo > 0, "Non-real root Gershgorin disk crosses real axis")
            push!(upper_ivs, (re_iv_h, im_iv_h))
            used[k] = true
            used[partner] = true
        end
    end
    req(length(real_ivs) + 2 * length(upper_ivs) == d, "Root classification count mismatch")
    return real_ivs, upper_ivs
end

struct MultipoleBlock
    c_iv::Ival
    R_iv::Ival
    S_iv::Vector{Ival}
    A_iv::Ival
    R_pow_p1::Ival
    pts_iv::Vector{Tuple{Ival, Ival}}
end

function build_multipole_blocks(edges::Vector{Rational{BigInt}}, slope_jumps::Vector{Rational{BigInt}}, blk_size::Int=48, order::Int=14)::Vector{MultipoleBlock}
    nz = Tuple{Rational{BigInt}, Rational{BigInt}}[]
    for i in 1:length(edges)
        if slope_jumps[i] != 0
            push!(nz, (edges[i], slope_jumps[i]))
        end
    end
    blocks = MultipoleBlock[]
    n_nz = length(nz)
    for start in 1:blk_size:n_nz
        stop = min(start + blk_size - 1, n_nz)
        e_lo = nz[start][1]
        e_hi = nz[stop][1]
        c_fr = (e_lo + e_hi) // BigInt(2)
        R_fr = (e_hi - e_lo) // BigInt(2)
        S_fr = fill(BigInt(0) // BigInt(1), order + 1)
        A_fr = BigInt(0) // BigInt(1)
        pts_iv = Tuple{Ival, Ival}[]
        for idx in start:stop
            ei, si = nz[idx]
            push!(pts_iv, (iv_from_rat(ei), iv_from_rat(si)))
            A_fr += abs(si)
            t = ei - c_fr
            pw = BigInt(1) // BigInt(1)
            for mk in 1:(order + 1)
                S_fr[mk] += si * pw
                pw *= t
            end
        end
        S_iv = Ival[iv_from_rat(x) for x in S_fr]
        push!(blocks, MultipoleBlock(iv_from_rat(c_fr), iv_from_rat(R_fr), S_iv, iv_from_rat(A_fr), iv_from_rat(R_fr ^ (order + 1)), pts_iv))
    end
    return blocks
end

function eval_block_for_real_root(re_iv::Ival, blk::MultipoleBlock, order::Int=14)::Ival
    w0 = iv_sub(re_iv, blk.c_iv)
    aw0 = iv_abs(w0)
    if blk.R_iv.hi > 0 && aw0.lo > BigInt(4) * blk.R_iv.hi
        log_aw0 = iv_log_pos(aw0)
        F0 = iv_mul(iv_mul(IV_HALF, iv_sqr(w0)), iv_sub(log_aw0, IV_3HALF))
        F1 = iv_mul(w0, iv_sub(log_aw0, IV_ONE))
        F2_half = iv_mul(IV_HALF, log_aw0)
        acc = iv_sub(iv_mul(blk.S_iv[1], F0), iv_mul(blk.S_iv[2], F1))
        acc = iv_add(acc, iv_mul(blk.S_iv[3], F2_half))
        inv_w = iv_div(IV_ONE, w0)
        pw = inv_w
        for k in 3:order
            denom = k * (k - 1) * (k - 2)
            term = iv_mul(iv_mul(blk.S_iv[k + 1], iv_from_frac(1, denom)), pw)
            acc = iv_sub(acc, term)
            pw = iv_mul(pw, inv_w)
        end
        q = iv_div(blk.R_iv, aw0)
        omq = iv_sub(IV_ONE, q)
        req(omq.lo > 0, "Layer B real multipole convergence ratio >= 1")
        q_pm1 = IV_ONE
        for _ in 1:(order - 1)
            q_pm1 = iv_mul(q_pm1, q)
        end
        rem = iv_div(
            iv_mul(iv_mul(blk.A_iv, q_pm1), iv_sqr(blk.R_iv)),
            iv_scale_int(omq, (order + 1) * order * (order - 1)),
        )
        return Ival(acc.lo - rem.hi, acc.hi + rem.hi)
    end
    acc = IV_ZERO
    for (ei_iv, si_iv) in blk.pts_iv
        acc = iv_add(acc, iv_mul(si_iv, iv_G_real(iv_sub(re_iv, ei_iv))))
    end
    return acc
end

function eval_block_for_complex_root(re_iv::Ival, im_iv::Ival, blk::MultipoleBlock, order::Int=14)::Ival
    dx = iv_sub(re_iv, blk.c_iv)
    r2 = iv_add(iv_sqr(dx), iv_sqr(im_iv))
    dist = iv_sqrt_nonneg(r2)
    if blk.R_iv.hi > 0 && dist.lo > BigInt(4) * blk.R_iv.hi
        log_r2 = iv_log_pos(r2)
        at = iv_atan2_pos_y(im_iv, dx)
        dx2 = iv_sqr(dx)
        y2 = iv_sqr(im_iv)
        re_F0 = iv_sub(
            iv_mul(iv_mul(IV_QUARTER, iv_sub(dx2, y2)), iv_sub(log_r2, IV_THREE)),
            iv_mul(iv_mul(dx, im_iv), at),
        )
        re_F1 = iv_sub(
            iv_mul(dx, iv_sub(iv_mul(IV_HALF, log_r2), IV_ONE)),
            iv_mul(im_iv, at),
        )
        re_F2_half = iv_mul(IV_QUARTER, log_r2)
        acc = iv_sub(iv_mul(blk.S_iv[1], re_F0), iv_mul(blk.S_iv[2], re_F1))
        acc = iv_add(acc, iv_mul(blk.S_iv[3], re_F2_half))
        inv_re = iv_div(dx, r2)
        inv_im = iv_neg(iv_div(im_iv, r2))
        pr, pi = inv_re, inv_im
        for k in 3:order
            denom = k * (k - 1) * (k - 2)
            term = iv_mul(iv_mul(blk.S_iv[k + 1], iv_from_frac(1, denom)), pr)
            acc = iv_sub(acc, term)
            npr = iv_sub(iv_mul(pr, inv_re), iv_mul(pi, inv_im))
            npi = iv_add(iv_mul(pr, inv_im), iv_mul(pi, inv_re))
            pr, pi = npr, npi
        end
        q = iv_div(blk.R_iv, dist)
        omq = iv_sub(IV_ONE, q)
        req(omq.lo > 0, "Layer B complex multipole convergence ratio >= 1")
        q_pm1 = IV_ONE
        for _ in 1:(order - 1)
            q_pm1 = iv_mul(q_pm1, q)
        end
        rem = iv_div(
            iv_mul(iv_mul(blk.A_iv, q_pm1), iv_sqr(blk.R_iv)),
            iv_scale_int(omq, (order + 1) * order * (order - 1)),
        )
        return Ival(acc.lo - rem.hi, acc.hi + rem.hi)
    end
    acc = IV_ZERO
    for (ei_iv, si_iv) in blk.pts_iv
        acc = iv_add(acc, iv_mul(si_iv, iv_G_complex(iv_sub(re_iv, ei_iv), im_iv)))
    end
    return acc
end

struct CertifiedRoots
    reals::Vector{Tuple{Ival, Ival}}
    uppers::Vector{Tuple{Ival, Ival, Ival}}
    lc_log_sum::Ival
end

function verify_layer_b(data::LayerAData)::Tuple{BigInt, Int, CertifiedRoots}
    m_iv = iv_from_rat(data.m)
    b_iv = Ival[iv_from_rat(bj) for bj in data.b]
    blocks = build_multipole_blocks(data.edges, data.slope_jumps, 48, 14)
    has_min = false
    min_int_lo = BigInt(0)
    total_roots = 0
    all_reals = Tuple{Ival, Ival}[]
    all_uppers = Tuple{Ival, Ival, Ival}[]
    lc_log_sum = IV_ZERO
    for j in 1:length(data.polys)
        coeffs = data.polys[j]
        real_ivs, upper_ivs = certify_poly_roots_gershgorin(coeffs, data.poly_roots_raw[j], data.root_scale_bits)
        total_roots += length(real_ivs) + 2 * length(upper_ivs)
        bj = b_iv[j]
        lc = coeffs[end]
        if lc > 1
            log_lc = iv_log_pos(iv_from_int(lc))
            total = iv_mul(m_iv, log_lc)
            lc_log_sum = iv_add(lc_log_sum, iv_mul(bj, log_lc))
        else
            total = IV_ZERO
        end
        for re_iv in real_ivs
            push!(all_reals, (bj, re_iv))
            for blk in blocks
                total = iv_add(total, eval_block_for_real_root(re_iv, blk, 14))
            end
        end
        for (re_iv, im_iv) in upper_ivs
            push!(all_uppers, (bj, re_iv, im_iv))
            acc = IV_ZERO
            for blk in blocks
                acc = iv_add(acc, eval_block_for_complex_root(re_iv, im_iv, blk, 14))
            end
            total = iv_add(total, iv_scale_int(acc, 2))
        end
        req(total.lo > 0, "Layer B failed: int log|Q_j| dmu not strictly positive")
        if !has_min || total.lo < min_int_lo
            min_int_lo = total.lo
            has_min = true
        end
        if (j % 5) == 0
            GC.gc(true)
        end
    end
    GC.gc(true)
    return min_int_lo, total_roots, CertifiedRoots(all_reals, all_uppers, lc_log_sum)
end

# ---------------------------------------------------------------------------
# Layer C: Exact 128-Bit Interval Positivity f(x) > 0 on All Active Cells
# ---------------------------------------------------------------------------
function iv_pow_pos(q::Ival, exp::Int)::Ival
    res = IV_ONE
    base = q
    e = exp
    while e > 0
        if (e & 1) == 1
            res = iv_mul(res, base)
        end
        e >>= 1
        if e > 0
            base = iv_sqr(base)
        end
    end
    return res
end

function build_far_taylor(
    c_iv::Ival,
    R_iv::Ival,
    e_far::Vector{Ival},
    s_far::Vector{Ival},
    far_reals::Vector{Tuple{Ival, Ival}},
    far_uppers::Vector{Tuple{Ival, Ival, Ival}},
    order::Int=14,
)
    a = fill(IV_ZERO, order + 1)
    err0 = BigInt(0)
    err1 = BigInt(0)
    err2 = BigInt(0)
    inv_d0 = iv_from_frac(1, (order + 1) * order * (order - 1))
    inv_d1 = iv_from_frac(1, order * (order - 1))
    inv_d2 = iv_from_frac(1, order - 1)
    for idx in 1:length(e_far)
        ei_iv = e_far[idx]
        si_iv = s_far[idx]
        u0 = iv_sub(c_iv, ei_iv)
        au0 = iv_abs(u0)
        req(au0.lo > BigInt(4) * R_iv.hi, "Layer C far-field separation condition violated")
        log_au0 = iv_log_pos(au0)
        a[1] = iv_add(a[1], iv_mul(si_iv, iv_mul(iv_mul(IV_HALF, iv_sqr(u0)), iv_sub(log_au0, IV_3HALF))))
        a[2] = iv_add(a[2], iv_mul(si_iv, iv_mul(u0, iv_sub(log_au0, IV_ONE))))
        a[3] = iv_add(a[3], iv_mul(si_iv, iv_mul(IV_HALF, log_au0)))
        inv_u = iv_div(IV_ONE, u0)
        p = inv_u
        for k in 3:order
            a[k + 1] = iv_add(a[k + 1], iv_mul(si_iv, p))
            if k < order
                p = iv_mul(p, inv_u)
            end
        end
        q = iv_mul(R_iv, iv_abs(inv_u))
        omq = iv_sub(IV_ONE, q)
        req(omq.lo > 0, "Layer C far-field geometric ratio >= 1")
        q_pm1 = iv_pow_pos(q, order - 1)
        base2 = iv_div(iv_mul(iv_abs(si_iv), q_pm1), omq)
        base1 = iv_mul(base2, R_iv)
        base0 = iv_mul(base1, R_iv)
        err2 += iv_mul(base2, inv_d2).hi
        err1 += iv_mul(base1, inv_d1).hi
        err0 += iv_mul(base0, inv_d0).hi
    end
    for k in 3:order
        sgn = ((k - 3) & 1) == 0 ? 1 : -1
        a[k + 1] = iv_mul(a[k + 1], iv_from_frac(sgn, k * (k - 1) * (k - 2)))
    end

    inv_op1 = iv_from_frac(1, order + 1)
    sgn_real = Ival[iv_from_frac(((k - 1) & 1) == 0 ? -1 : 1, k) for k in 1:order]
    sgn_cplx = Ival[iv_from_frac(((k - 1) & 1) == 0 ? -2 : 2, k) for k in 1:order]

    for (bj, re_iv) in far_reals
        u0 = iv_sub(c_iv, re_iv)
        au0 = iv_abs(u0)
        req(au0.lo > BigInt(4) * R_iv.hi, "Layer C far-root real separation violated")
        a[1] = iv_sub(a[1], iv_mul(bj, iv_log_pos(au0)))
        inv_u = iv_div(IV_ONE, u0)
        p = inv_u
        for k in 1:order
            a[k + 1] = iv_add(a[k + 1], iv_mul(bj, iv_mul(sgn_real[k], p)))
            if k < order
                p = iv_mul(p, inv_u)
            end
        end
        inv_au0 = iv_abs(inv_u)
        q = iv_mul(R_iv, inv_au0)
        omq = iv_sub(IV_ONE, q)
        req(omq.lo > 0, "Layer C far-root real ratio >= 1")
        inv_omq = iv_div(IV_ONE, omq)
        q_pm1 = iv_pow_pos(q, order - 1)
        q_p = iv_mul(q_pm1, q)
        q_pp1 = iv_mul(q_p, q)
        err0 += iv_mul(bj, iv_mul(iv_mul(q_pp1, inv_omq), inv_op1)).hi
        err1 += iv_mul(bj, iv_mul(iv_mul(q_p, inv_au0), inv_omq)).hi
        err2 += iv_mul(bj, iv_mul(iv_scale_int(iv_mul(q_pm1, iv_sqr(inv_au0)), order), iv_sqr(inv_omq))).hi
    end

    for (bj, re_iv, im_iv) in far_uppers
        dx = iv_sub(c_iv, re_iv)
        r2 = iv_add(iv_sqr(dx), iv_sqr(im_iv))
        dist = iv_sqrt_nonneg(r2)
        req(dist.lo > BigInt(4) * R_iv.hi, "Layer C far-root complex separation violated")
        a[1] = iv_sub(a[1], iv_mul(bj, iv_log_pos(r2)))
        inv_r2 = iv_div(IV_ONE, r2)
        inv_re = iv_mul(dx, inv_r2)
        inv_im = iv_neg(iv_mul(im_iv, inv_r2))
        pr, pi = inv_re, inv_im
        for k in 1:order
            a[k + 1] = iv_add(a[k + 1], iv_mul(bj, iv_mul(sgn_cplx[k], pr)))
            if k < order
                npr = iv_sub(iv_mul(pr, inv_re), iv_mul(pi, inv_im))
                npi = iv_add(iv_mul(pr, inv_im), iv_mul(pi, inv_re))
                pr, pi = npr, npi
            end
        end
        inv_dist = iv_div(IV_ONE, dist)
        q = iv_mul(R_iv, inv_dist)
        omq = iv_sub(IV_ONE, q)
        req(omq.lo > 0, "Layer C far-root complex ratio >= 1")
        inv_omq = iv_div(IV_ONE, omq)
        q_pm1 = iv_pow_pos(q, order - 1)
        q_p = iv_mul(q_pm1, q)
        q_pp1 = iv_mul(q_p, q)
        bj2 = iv_scale_int(bj, 2)
        err0 += iv_mul(bj2, iv_mul(iv_mul(q_pp1, inv_omq), inv_op1)).hi
        err1 += iv_mul(bj2, iv_mul(iv_mul(q_p, inv_dist), inv_omq)).hi
        err2 += iv_mul(bj2, iv_mul(iv_scale_int(iv_mul(q_pm1, inv_r2), order), iv_sqr(inv_omq))).hi
    end

    return a, Ival(-err0, err0), Ival(-err1, err1), Ival(-err2, err2)
end

function split_far_roots(
    c_iv::Ival,
    R_iv::Ival,
    reals::Vector{Tuple{Ival, Ival}},
    uppers::Vector{Tuple{Ival, Ival, Ival}},
)
    thr = BigInt(6) * R_iv.hi
    far_r = Tuple{Ival, Ival}[]
    near_r = Tuple{Ival, Ival}[]
    for item in reals
        au0 = iv_abs(iv_sub(c_iv, item[2]))
        if au0.lo > thr && au0.lo > 0
            push!(far_r, item)
        else
            push!(near_r, item)
        end
    end
    far_u = Tuple{Ival, Ival, Ival}[]
    near_u = Tuple{Ival, Ival, Ival}[]
    for item in uppers
        dx = iv_sub(c_iv, item[2])
        dist = iv_sqrt_nonneg(iv_add(iv_sqr(dx), iv_sqr(item[3])))
        if dist.lo > thr && dist.lo > 0
            push!(far_u, item)
        else
            push!(near_u, item)
        end
    end
    return far_r, near_r, far_u, near_u
end

function eval_taylor_01(t_iv::Ival, coeffs::Vector{Ival})
    v = IV_ZERO
    d1 = IV_ZERO
    for idx in length(coeffs):-1:1
        d1 = iv_add(iv_mul(d1, t_iv), v)
        v = iv_add(iv_mul(v, t_iv), coeffs[idx])
    end
    return v, d1
end

function eval_taylor_012(t_iv::Ival, coeffs::Vector{Ival})
    v = IV_ZERO
    d1 = IV_ZERO
    d2 = IV_ZERO
    for idx in length(coeffs):-1:1
        d2 = iv_add(iv_mul(d2, t_iv), d1)
        d1 = iv_add(iv_mul(d1, t_iv), v)
        v = iv_add(iv_mul(v, t_iv), coeffs[idx])
    end
    return v, d1, iv_scale_int(d2, 2)
end

mutable struct LayerCStats
    total_leaves::Int
    max_depth_seen::Int
    has_min::Bool
    min_cert_lb::BigInt
end

struct CellCtx
    cell_k::Int
    c_L::Int
    c_R::Int
    max_depth::Int
    c_blk::Ival
    t_coeffs::Vector{Ival}
    err0_iv::Ival
    err1_iv::Ival
    err2_iv::Ival
    has_mt::Bool
    c_mid::Ival
    mt_coeffs::Vector{Ival}
    me0_iv::Ival
    me1_iv::Ival
    me2_iv::Ival
    has_ct::Bool
    c_cell::Ival
    ct_coeffs::Vector{Ival}
    ce0_iv::Ival
    ce1_iv::Ival
    ce2_iv::Ival
    near_knots::Vector{Tuple{Ival, Ival}}
    cell_near_r::Vector{Tuple{Ival, Ival}}
    cell_near_u::Vector{Tuple{Ival, Ival, Ival}}
    edges_iv::Vector{Ival}
    slopes_ex::Vector{Rational{BigInt}}
    slopes_iv::Vector{Ival}
    sj_ex::Vector{Rational{BigInt}}
    sj_iv::Vector{Ival}
    iv_neg_two::Ival
end

function certify_sub!(ctx::CellCtx, stats::LayerCStats, u_iv::Ival, v_iv::Ival, depth::Int)::Nothing
    if depth > stats.max_depth_seen
        stats.max_depth_seen = depth
    end
    r = iv_mul(IV_HALF, iv_sub(v_iv, u_iv))
    c = iv_mul(IV_HALF, iv_add(u_iv, v_iv))
    I_iv = Ival(u_iv.lo, v_iv.hi)

    uf_c, ufp_c = eval_taylor_01(iv_sub(c, ctx.c_blk), ctx.t_coeffs)
    _, _, ufpp_I = eval_taylor_012(iv_sub(I_iv, ctx.c_blk), ctx.t_coeffs)
    g_c = iv_add(uf_c, ctx.err0_iv)
    gp_c = iv_add(ufp_c, ctx.err1_iv)
    L_lb = iv_add(ufpp_I, ctx.err2_iv).lo

    if ctx.has_mt
        mf_c, mfp_c = eval_taylor_01(iv_sub(c, ctx.c_mid), ctx.mt_coeffs)
        _, _, mfpp_I = eval_taylor_012(iv_sub(I_iv, ctx.c_mid), ctx.mt_coeffs)
        g_c = iv_add(g_c, iv_add(mf_c, ctx.me0_iv))
        gp_c = iv_add(gp_c, iv_add(mfp_c, ctx.me1_iv))
        L_lb += iv_add(mfpp_I, ctx.me2_iv).lo
    end

    if ctx.has_ct
        cf_c, cfp_c = eval_taylor_01(iv_sub(c, ctx.c_cell), ctx.ct_coeffs)
        _, _, cfpp_I = eval_taylor_012(iv_sub(I_iv, ctx.c_cell), ctx.ct_coeffs)
        g_c = iv_add(g_c, iv_add(cf_c, ctx.ce0_iv))
        gp_c = iv_add(gp_c, iv_add(cfp_c, ctx.ce1_iv))
        L_lb += iv_add(cfpp_I, ctx.ce2_iv).lo
    end

    sec_alpha = IV_ZERO
    sec_beta = IV_ZERO
    can_use_2nd = true

    for (ei_iv, si_iv) in ctx.near_knots
        u_nk = iv_sub(c, ei_iv)
        lg_nk = iv_log_pos(iv_abs(u_nk))
        g_c = iv_add(g_c, iv_mul(si_iv, iv_mul(iv_mul(IV_HALF, iv_sqr(u_nk)), iv_sub(lg_nk, IV_3HALF))))
        gp_c = iv_add(gp_c, iv_mul(si_iv, iv_mul(u_nk, iv_sub(lg_nk, IV_ONE))))
    end

    cell_k = ctx.cell_k
    c_L = ctx.c_L
    c_R = ctx.c_R
    edges_iv = ctx.edges_iv
    slopes_ex = ctx.slopes_ex
    slopes_iv = ctx.slopes_iv
    sj_ex = ctx.sj_ex
    sj_iv = ctx.sj_iv

    for j in c_L:(cell_k - 2)
        slopes_ex[j] == 0 && continue
        mj = slopes_iv[j]
        ej = edges_iv[j]
        ej1 = edges_iv[j + 1]
        ratio = slopes_ex[j] > 0 ? iv_div(iv_sub(v_iv, ej), iv_sub(v_iv, ej1)) : iv_div(iv_sub(u_iv, ej), iv_sub(u_iv, ej1))
        L_lb += iv_mul(mj, iv_log_pos(ratio)).lo
    end

    for j in (cell_k + 2):(c_R - 1)
        slopes_ex[j] == 0 && continue
        mj = slopes_iv[j]
        ej = edges_iv[j]
        ej1 = edges_iv[j + 1]
        ratio = slopes_ex[j] > 0 ? iv_div(iv_sub(ej, v_iv), iv_sub(ej1, v_iv)) : iv_div(iv_sub(ej, u_iv), iv_sub(ej1, u_iv))
        L_lb += iv_mul(mj, iv_log_pos(ratio)).lo
    end

    if cell_k - 1 >= c_L && slopes_ex[cell_k - 1] != 0
        mk1 = slopes_iv[cell_k - 1]
        ek1 = edges_iv[cell_k - 1]
        d_bnd = slopes_ex[cell_k - 1] > 0 ? iv_sub(u_iv, ek1) : iv_sub(v_iv, ek1)
        L_lb += iv_mul(mk1, iv_log_pos(d_bnd)).lo
    end

    if cell_k + 1 < c_R && slopes_ex[cell_k + 1] != 0
        mk2 = iv_neg(slopes_iv[cell_k + 1])
        ek2 = edges_iv[cell_k + 2]
        d_bnd = (-slopes_ex[cell_k + 1]) > 0 ? iv_sub(ek2, v_iv) : iv_sub(ek2, u_iv)
        L_lb += iv_mul(mk2, iv_log_pos(d_bnd)).lo
    end

    for idx_i in (cell_k, cell_k + 1)
        sj_ex[idx_i] == 0 && continue
        ea_i = edges_iv[idx_i]
        sa_i = sj_iv[idx_i]
        is_pos = (sj_ex[idx_i] > 0)
        d_lo = idx_i == cell_k ? iv_sub(u_iv, ea_i) : iv_sub(ea_i, v_iv)
        d_hi = idx_i == cell_k ? iv_sub(v_iv, ea_i) : iv_sub(ea_i, u_iv)
        if is_pos && d_hi.hi <= UNIT
            gu = iv_G_real(iv_sub(u_iv, ea_i))
            gv = iv_G_real(iv_sub(v_iv, ea_i))
            sec_alpha = iv_add(sec_alpha, iv_mul(sa_i, iv_mul(IV_HALF, iv_add(gu, gv))))
            sec_beta = iv_add(sec_beta, iv_mul(sa_i, iv_div(iv_sub(gv, gu), iv_sub(v_iv, u_iv))))
        else
            g_c = iv_add(g_c, iv_mul(sa_i, iv_G_real(iv_sub(c, ea_i))))
            gp_c = iv_add(gp_c, iv_mul(sa_i, iv_G_prime_real(iv_sub(c, ea_i))))
            if !is_pos
                if d_hi.lo <= 0
                    can_use_2nd = false
                    break
                end
                L_lb += iv_mul(sa_i, iv_log_pos(d_hi)).lo
            else
                if d_lo.lo <= 0
                    can_use_2nd = false
                    break
                end
                L_lb += iv_mul(sa_i, iv_log_pos(d_lo)).lo
            end
        end
    end

    has_root_I = false
    if can_use_2nd
        for (bj, re_iv) in ctx.cell_near_r
            diff_I = iv_sub(I_iv, re_iv)
            if iv_contains_zero(diff_I)
                has_root_I = true
                max_d = iv_abs(diff_I).hi
                if max_d <= 0
                    can_use_2nd = false
                    break
                end
                sec_alpha = iv_sub(sec_alpha, iv_mul(bj, iv_log_pos(Ival(max_d, max_d))))
            else
                u_c = iv_sub(c, re_iv)
                g_c = iv_sub(g_c, iv_mul(bj, iv_log_pos(iv_abs(u_c))))
                gp_c = iv_sub(gp_c, iv_div(bj, u_c))
                max_d = iv_abs(diff_I).hi
                L_lb += iv_div(bj, iv_sqr(Ival(max_d, max_d))).lo
            end
        end
    end

    if can_use_2nd
        for (bj, re_iv, im_iv) in ctx.cell_near_u
            dx_c = iv_sub(c, re_iv)
            y2 = iv_sqr(im_iv)
            r2_c = iv_add(iv_sqr(dx_c), y2)
            g_c = iv_sub(g_c, iv_mul(bj, iv_log_pos(r2_c)))
            gp_c = iv_sub(gp_c, iv_div(iv_mul(iv_scale_int(bj, 2), dx_c), r2_c))
            u2_I = iv_sqr(iv_sub(I_iv, re_iv))
            d2_dir = iv_div(iv_scale_int(iv_sub(u2_I, y2), 2), iv_sqr(iv_add(u2_I, y2))).lo
            d2_glb = iv_div(ctx.iv_neg_two, y2).lo
            d2_best = d2_dir > d2_glb ? d2_dir : d2_glb
            L_lb += iv_mul(bj, Ival(d2_best, d2_best)).lo
        end
    end

    if can_use_2nd
        A0 = iv_add(g_c, sec_alpha)
        A1 = iv_add(gp_c, sec_beta)
        L_iv = Ival(L_lb, L_lb)
        quad_term = iv_mul(IV_HALF, iv_mul(L_iv, iv_sqr(r)))
        a1r = iv_mul(A1, r)
        end_L = iv_add(iv_sub(A0, a1r), quad_term)
        end_R = iv_add(iv_add(A0, a1r), quad_term)
        min_end = end_L.lo < end_R.lo ? end_L.lo : end_R.lo
        cert_lb = if L_lb > 0
            abs_A1 = iv_abs(A1)
            Lr = iv_mul(L_iv, r)
            if abs_A1.lo > Lr.hi
                min_end
            else
                vtx = iv_sub(A0, iv_div(iv_sqr(A1), iv_scale_int(L_iv, 2)))
                vtx.lo < min_end ? vtx.lo : min_end
            end
        else
            min_end
        end
        if cert_lb > 0
            stats.total_leaves += 1
            if !stats.has_min || cert_lb < stats.min_cert_lb
                stats.min_cert_lb = cert_lb
                stats.has_min = true
            end
            return nothing
        elseif depth >= 2 && !has_root_I && A0.hi <= 0
            fc_ex = g_c
            for idx_i in (cell_k, cell_k + 1)
                if sj_ex[idx_i] > 0
                    d_hi_chk = idx_i == cell_k ? iv_sub(v_iv, edges_iv[idx_i]) : iv_sub(edges_iv[idx_i], u_iv)
                    if d_hi_chk.hi <= UNIT
                        fc_ex = iv_add(fc_ex, iv_mul(sj_iv[idx_i], iv_G_real(iv_sub(c, edges_iv[idx_i]))))
                    end
                end
            end
            req(fc_ex.hi > 0, "Layer C counterexample: f(c) <= 0")
        end
    end

    req(depth < ctx.max_depth, "Layer C max bisection depth exceeded on cell " * string(cell_k))
    mid = iv_mul(IV_HALF, iv_add(u_iv, v_iv))
    certify_sub!(ctx, stats, u_iv, mid, depth + 1)
    certify_sub!(ctx, stats, mid, v_iv, depth + 1)
    return nothing
end

function verify_layer_c(data::LayerAData, cert_roots::CertifiedRoots, max_block_cells::Int=140, max_midi_cells::Int=14, max_depth::Int=24)
    edges = data.edges
    dens = data.dens
    slopes_ex = data.slopes
    sj_ex = data.slope_jumps

    edges_iv = Ival[iv_from_rat(e) for e in edges]
    slopes_iv = Ival[iv_from_rat(mj) for mj in slopes_ex]
    sj_iv = Ival[iv_from_rat(s) for s in sj_ex]
    n_knots = length(edges)
    n_cells = n_knots - 1

    active_cells = Int[k for k in 1:n_cells if dens[k] > 0 || dens[k + 1] > 0]
    req(!isempty(active_cells), "No active support cells found")

    function append_range_abel!(e_out::Vector{Ival}, s_out::Vector{Ival}, L::Int, R::Int)
        R <= L && return nothing
        if slopes_ex[L] != 0
            push!(e_out, edges_iv[L])
            push!(s_out, slopes_iv[L])
        end
        for i in (L + 1):(R - 1)
            if sj_ex[i] != 0
                push!(e_out, edges_iv[i])
                push!(s_out, sj_iv[i])
            end
        end
        if slopes_ex[R - 1] != 0
            push!(e_out, edges_iv[R])
            push!(s_out, iv_neg(slopes_iv[R - 1]))
        end
        return nothing
    end

    function group_cells(cell_list::Vector{Int}, max_cnt::Int, max_w::Rational{BigInt})::Vector{Vector{Int}}
        out = Vector{Int}[]
        cur = Int[cell_list[1]]
        bs = edges[cell_list[1]]
        for idx in 2:length(cell_list)
            k = cell_list[idx]
            if k == cur[end] + 1 && length(cur) < max_cnt && (edges[k + 1] - bs) <= max_w
                push!(cur, k)
            else
                push!(out, cur)
                cur = Int[k]
                bs = edges[k]
            end
        end
        push!(out, cur)
        return out
    end

    macro_blocks = group_cells(active_cells, max_block_cells, BigInt(1) // BigInt(16))
    iv_neg_two = iv_from_int(-2)

    stats = LayerCStats(0, 0, false, BigInt(0))
    min_far_thresh = BigInt(1) // BigInt(1000000)
    min_mfar_thresh = BigInt(1) // BigInt(10000000)
    min_cfar_thresh = BigInt(1) // BigInt(100000000)
    midi_max_w = BigInt(1) // BigInt(128)

    for (blk_idx, blk) in enumerate(macro_blocks)
        k0 = blk[1]
        k1 = blk[end]
        c_blk_fr = (edges[k0] + edges[k1 + 1]) // BigInt(2)
        R_blk_fr = (edges[k1 + 1] - edges[k0]) // BigInt(2)
        c_blk = iv_from_rat(c_blk_fr)
        R_blk = iv_from_rat(R_blk_fr)
        far_thresh = max(BigInt(6) * R_blk_fr, min_far_thresh)

        j_L = k0 > 1 ? k0 - 1 : 1
        while j_L > 1 && abs(edges[j_L] - c_blk_fr) <= far_thresh
            j_L -= 1
        end
        j_R = k1 + 2 <= n_knots ? k1 + 2 : n_knots
        while j_R < n_knots && abs(edges[j_R] - c_blk_fr) <= far_thresh
            j_R += 1
        end

        e_far = Ival[]
        s_far = Ival[]
        append_range_abel!(e_far, s_far, 1, j_L)
        append_range_abel!(e_far, s_far, j_R, n_knots)
        blk_far_r, blk_near_r, blk_far_u, blk_near_u = split_far_roots(c_blk, R_blk, cert_roots.reals, cert_roots.uppers)
        t_coeffs, err0_iv, err1_iv, err2_iv = build_far_taylor(c_blk, R_blk, e_far, s_far, blk_far_r, blk_far_u, 14)
        t_coeffs[1] = iv_sub(t_coeffs[1], cert_roots.lc_log_sum)

        midi_blocks = group_cells(blk, max_midi_cells, midi_max_w)
        for mblk in midi_blocks
            m0 = mblk[1]
            m1 = mblk[end]
            c_mid_fr = (edges[m0] + edges[m1 + 1]) // BigInt(2)
            R_mid_fr = (edges[m1 + 1] - edges[m0]) // BigInt(2)
            c_mid = iv_from_rat(c_mid_fr)
            R_mid = iv_from_rat(R_mid_fr)
            mfar_thresh = max(BigInt(6) * R_mid_fr, min_mfar_thresh)

            m_L = max(j_L, m0 - 1)
            while m_L > j_L && abs(edges[m_L] - c_mid_fr) <= mfar_thresh
                m_L -= 1
            end
            m_R = min(j_R, m1 + 2)
            while m_R < j_R && abs(edges[m_R] - c_mid_fr) <= mfar_thresh
                m_R += 1
            end

            me_far = Ival[]
            ms_far = Ival[]
            append_range_abel!(me_far, ms_far, j_L, m_L)
            append_range_abel!(me_far, ms_far, m_R, j_R)
            mid_far_r, mid_near_r, mid_far_u, mid_near_u = split_far_roots(c_mid, R_mid, blk_near_r, blk_near_u)
            has_mt = !isempty(me_far) || !isempty(mid_far_r) || !isempty(mid_far_u)
            mt_coeffs, me0_iv, me1_iv, me2_iv = if has_mt
                build_far_taylor(c_mid, R_mid, me_far, ms_far, mid_far_r, mid_far_u, 12)
            else
                (Ival[], IV_ZERO, IV_ZERO, IV_ZERO)
            end

            for cell_k in mblk
                c_cell_fr = (edges[cell_k] + edges[cell_k + 1]) // BigInt(2)
                r_cell_fr = (edges[cell_k + 1] - edges[cell_k]) // BigInt(2)
                c_cell = iv_from_rat(c_cell_fr)
                r_cell = iv_from_rat(r_cell_fr)
                cfar_thresh = max(BigInt(6) * r_cell_fr, min_cfar_thresh)

                c_L = max(m_L, cell_k - 1)
                while c_L > m_L && abs(edges[c_L] - c_cell_fr) <= cfar_thresh
                    c_L -= 1
                end
                c_R = min(m_R, cell_k + 2)
                while c_R < m_R && abs(edges[c_R] - c_cell_fr) <= cfar_thresh
                    c_R += 1
                end

                ce_far = Ival[]
                cs_far = Ival[]
                append_range_abel!(ce_far, cs_far, m_L, c_L)
                append_range_abel!(ce_far, cs_far, c_R, m_R)
                cell_far_r, cell_near_r, cell_far_u, cell_near_u = split_far_roots(c_cell, r_cell, mid_near_r, mid_near_u)
                has_ct = !isempty(ce_far) || !isempty(cell_far_r) || !isempty(cell_far_u)
                ct_coeffs, ce0_iv, ce1_iv, ce2_iv = if has_ct
                    build_far_taylor(c_cell, r_cell, ce_far, cs_far, cell_far_r, cell_far_u, 12)
                else
                    (Ival[], IV_ZERO, IV_ZERO, IV_ZERO)
                end

                # Precompute telescoped Abel near-field knots for exact g_c and gp_c
                near_knots = Tuple{Ival, Ival}[]
                if cell_k - 1 >= c_L
                    if slopes_ex[c_L] != 0
                        push!(near_knots, (edges_iv[c_L], slopes_iv[c_L]))
                    end
                    for idx_n in (c_L + 1):(cell_k - 1)
                        if sj_ex[idx_n] != 0
                            push!(near_knots, (edges_iv[idx_n], sj_iv[idx_n]))
                        end
                    end
                end
                if cell_k + 1 < c_R
                    for idx_n in (cell_k + 2):(c_R - 1)
                        if sj_ex[idx_n] != 0
                            push!(near_knots, (edges_iv[idx_n], sj_iv[idx_n]))
                        end
                    end
                    if slopes_ex[c_R - 1] != 0
                        push!(near_knots, (edges_iv[c_R], iv_neg(slopes_iv[c_R - 1])))
                    end
                end

                ctx = CellCtx(
                    cell_k, c_L, c_R, max_depth,
                    c_blk, t_coeffs, err0_iv, err1_iv, err2_iv,
                    has_mt, c_mid, mt_coeffs, me0_iv, me1_iv, me2_iv,
                    has_ct, c_cell, ct_coeffs, ce0_iv, ce1_iv, ce2_iv,
                    near_knots, cell_near_r, cell_near_u,
                    edges_iv, slopes_ex, slopes_iv, sj_ex, sj_iv, iv_neg_two,
                )
                certify_sub!(ctx, stats, edges_iv[cell_k], edges_iv[cell_k + 1], 0)
            end
        end
        GC.gc(true)
    end

    return stats.total_leaves, stats.max_depth_seen, stats.min_cert_lb, length(active_cells)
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

unit_int_to_dec(val::BigInt, digits::Int)::String = rat_to_dec(val // UNIT, digits)

# ---------------------------------------------------------------------------
# 14 Built-In Adversarial Negative Controls
# ---------------------------------------------------------------------------
function run_negative_controls(base_cert::Dict{String, Any})::Int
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
    expect_reject("NC01_float_literal", () -> parse_strict_json("{\"bound\": 1.805}"))
    expect_reject("NC02_dup_key", () -> parse_strict_json("{\"a\": {\"x\": 1, \"x\": 2}}"))
    expect_reject("NC03_invalid_unicode", () -> parse_strict_json("{\"a\": \"\\uZZZZ\"}"))

    function mut_a(fn::Function)
        c = deepcopy(base_cert)
        fn(c)
        verify_layer_a(c)
    end

    expect_reject("NC04_worse_than_sota", () -> begin
        syn = Dict{String, Any}(
            "schema" => "teorth_c86a_ub_smith_pwlinear_v1",
            "claimed_bound_exact" => "8/3",
            "knot_scale_bits" => BigInt(1),
            "dens_scale_bits" => BigInt(1),
            "root_scale_bits" => BigInt(64),
            "knot_ints" => Any["2", "4", "10"],
            "dens_ints" => Any["0", "2", "0"],
            "b_ints" => Any["1"],
            "polynomials" => Any[Dict{String, Any}(
                "coeffs" => Any[BigInt(0), BigInt(1)],
                "inert_prime" => BigInt(2),
                "roots_dyadic" => Any[Any["0", "0"]],
            )],
        )
        verify_layer_a(syn)
    end)

    expect_reject("NC05_bound_mismatch", () -> mut_a(c -> (c["claimed_bound_exact"] = "18054000000/10000000000")))
    expect_reject("NC06_knot_order_fail", () -> mut_a(c -> begin
        ks = c["knot_ints"]::Vector{Any}
        ks[11], ks[12] = ks[12], ks[11]
    end))
    expect_reject("NC07_boundary_dens_nonzero", () -> mut_a(c -> (c["dens_ints"][1] = "1")))
    expect_reject("NC08_neg_density", () -> mut_a(c -> (c["dens_ints"][11] = "-1")))
    expect_reject("NC09_poly_reducible", () -> mut_a(c -> begin
        rb = Int(c["root_scale_bits"]::BigInt)
        c["polynomials"][1] = Dict{String, Any}(
            "coeffs" => Any[BigInt(2), BigInt(-3), BigInt(1)],
            "inert_prime" => BigInt(2),
            "roots_dyadic" => Any[Any[string(BigInt(1) << rb), "0"], Any[string(BigInt(2) << rb), "0"]],
        )
    end))
    expect_reject("NC10_deg_sum_violation", () -> mut_a(c -> begin
        db = Int(c["dens_scale_bits"]::BigInt)
        c["b_ints"][1] = string(BigInt(1) << (db + 2))
    end))
    expect_reject("NC11_nonpos_weight", () -> mut_a(c -> (c["b_ints"][1] = "0")))
    expect_reject("NC12_gershgorin_overlap", () -> begin
        c = deepcopy(base_cert)
        p4 = c["polynomials"][4]::Dict{String, Any}
        rd = p4["roots_dyadic"]::Vector{Any}
        rd[2] = copy(rd[1])
        data = verify_layer_a(c)
        verify_layer_b(data)
    end)
    expect_reject("NC13_layer_b_int_log_neg", () -> begin
        sc_r = BigInt(1) << 64
        syn = Dict{String, Any}(
            "schema" => "teorth_c86a_ub_smith_pwlinear_v1",
            "claimed_bound_exact" => "1/1",
            "knot_scale_bits" => BigInt(1),
            "dens_scale_bits" => BigInt(2),
            "root_scale_bits" => BigInt(64),
            "knot_ints" => Any["1", "2", "3"],
            "dens_ints" => Any["0", "4", "0"],
            "b_ints" => Any["1"],
            "polynomials" => Any[Dict{String, Any}(
                "coeffs" => Any[BigInt(-1), BigInt(1)],
                "inert_prime" => BigInt(2),
                "roots_dyadic" => Any[Any[string(sc_r), "0"]],
            )],
        )
        data = verify_layer_a(syn)
        verify_layer_b(data)
    end)
    expect_reject("NC14_layer_c_f_neg", () -> begin
        sc_r = BigInt(1) << 64
        syn = Dict{String, Any}(
            "schema" => "teorth_c86a_ub_smith_pwlinear_v1",
            "claimed_bound_exact" => "3/2",
            "knot_scale_bits" => BigInt(1),
            "dens_scale_bits" => BigInt(2),
            "root_scale_bits" => BigInt(64),
            "knot_ints" => Any["2", "3", "4"],
            "dens_ints" => Any["0", "4", "0"],
            "b_ints" => Any["1"],
            "polynomials" => Any[Dict{String, Any}(
                "coeffs" => Any[BigInt(1), BigInt(1)],
                "inert_prime" => BigInt(2),
                "roots_dyadic" => Any[Any[string(-sc_r), "0"]],
            )],
        )
        data = verify_layer_a(syn)
        _, _, cert_roots = verify_layer_b(data)
        verify_layer_c(data, cert_roots)
    end)
    expect_reject("NC15_non_ascii_digits", () -> parse_int_str("\u0661\u0662\u00b2", "nc15"))

    return passed
end

function main()
    t0 = time_ns()
    default_cert = joinpath(dirname(abspath(@__FILE__)), "c86a_ub_cert.json")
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
        data = verify_layer_a(cert)
        min_int_lo, total_roots, cert_roots = verify_layer_b(data)
        leaves, max_d, min_f_lo, act_cells = verify_layer_c(data, cert_roots)
        nc_count = skip_nc ? 0 : run_negative_controls(cert)
        dt_ms = div(time_ns() - t0, UInt64(1000000))
        println("KNOTS=", length(data.edges))
        println("ACTIVE_CELLS=", act_cells)
        println("POLYNOMIALS_IRRED_CERTIFIED=", length(data.polys))
        println("COMPLEX_ROOTS_GERSHGORIN_CERTIFIED=", total_roots)
        println("CLAIMED_BOUND_EXACT=", fmt_rat(data.bound))
        println("CLAIMED_BOUND_DECIMAL=", rat_to_dec(data.bound, 12))
        println("LAYER_B_MIN_INT_LO=", unit_int_to_dec(min_int_lo, 12))
        println("LAYER_C_LEAVES=", leaves)
        println("LAYER_C_MAX_DEPTH=", max_d)
        println("LAYER_C_MIN_F_LO=", unit_int_to_dec(min_f_lo, 12))
        println("LIVE_SOTA_BEATEN=", fmt_rat(LIVE_SOTA))
        println("BUILTIN_NCS_REJECTED=", nc_count, "/15")
        println("ELAPSED_MS=", dt_ms)
        println("VERIFIED: C_86a_UB PASS")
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
