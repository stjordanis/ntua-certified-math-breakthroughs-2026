"""Independent Engine 1 Pure-Stdlib Exact-Rational Verifier for WR #88 (C_95a UB).

Zero third-party imports, zero floats, zero assert, zero eval/exec/compile/pickle.
Strict RFC-8259 zero-float JSON parser, canonical SHA-256 pinning for sota_reference,
upstream_bridge, and lra_margin_blocks, full exact rational arithmetic replay,
99 exact rational Fourier-Motzkin descent proofs, 36 exact rational Fourier-Motzkin
antipode proofs, 45x2 = 90 exact rational Fourier-Motzkin QF_LRA margin proofs,
and 26 built-in negative controls.
"""
import copy
import hashlib
import sys
from fractions import Fraction
from pathlib import Path

EXPECTED_SCHEMA = "wr88_c95a_ub_v1"
EXPECTED_SOTA_SHA256 = "204f0a68b7ed3ae8842bc0ecd5ba8bf41a8fa515de20e74543366c909d0be7a8"
EXPECTED_BRIDGE_SHA256 = "6c6dd9d69abb33569be67ba0980ad2f260a07849afd5e7425c29d9671b1832f0"
EXPECTED_LRA_SHA256 = "928cca93743d5416acb34efdc53956a866a3d9f6ed33416756a6745d46e9bd3d"


class VerificationError(Exception):
    pass


def fail(msg):
    raise VerificationError(msg)


def sha256_hex(data):
    return hashlib.sha256(data).hexdigest()


# ---------------- Strict RFC-8259 Zero-Float JSON Parser ----------------

def parse_strict_json(raw_bytes):
    try:
        s = raw_bytes.decode("utf-8")
    except UnicodeDecodeError:
        fail("invalid UTF-8")
    n = len(s)
    pos = 0

    def skip_ws():
        nonlocal pos
        while pos < n and s[pos] in " \t\r\n":
            pos += 1

    def parse_str():
        nonlocal pos
        if pos >= n or s[pos] != '"':
            fail("expected string")
        pos += 1
        out = []
        while pos < n:
            idx_q = s.find('"', pos)
            idx_b = s.find('\\', pos)
            if idx_q == -1:
                fail("unterminated string")
            stop = idx_q if (idx_b == -1 or idx_q < idx_b) else idx_b
            seg = s[pos:stop]
            for ch in seg:
                if ord(ch) < 32:
                    fail("unescaped control character in string")
            if seg:
                out.append(seg)
            pos = stop
            if s[pos] == '"':
                pos += 1
                return "".join(out)
            pos += 1
            if pos >= n:
                fail("unterminated escape")
            esc = s[pos]
            pos += 1
            if esc == '"':
                out.append('"')
            elif esc == '\\':
                out.append('\\')
            elif esc == '/':
                out.append('/')
            elif esc == 'b':
                out.append('\b')
            elif esc == 'f':
                out.append('\f')
            elif esc == 'n':
                out.append('\n')
            elif esc == 'r':
                out.append('\r')
            elif esc == 't':
                out.append('\t')
            elif esc == 'u':
                if pos + 4 > n:
                    fail("truncated unicode escape")
                hx = s[pos:pos + 4]
                for c in hx:
                    if c not in "0123456789abcdefABCDEF":
                        fail("invalid unicode escape")
                code = int(hx, 16)
                pos += 4
                if 55296 <= code <= 57343:
                    fail("surrogate code point rejected")
                out.append(chr(code))
            else:
                fail("invalid escape sequence")
        fail("unterminated string")

    def parse_int():
        nonlocal pos
        start = pos
        if s[pos] == '-':
            pos += 1
            if pos >= n:
                fail("bare minus")
        if s[pos] == '0':
            pos += 1
            if pos < n and s[pos] in "0123456789":
                fail("leading zero in integer")
        elif s[pos] in "123456789":
            while pos < n and s[pos] in "0123456789":
                pos += 1
        else:
            fail("invalid number")
        if pos < n and s[pos] in ".eE":
            fail("floating-point number strictly forbidden")
        return int(s[start:pos])

    def parse_val(depth=0):
        nonlocal pos
        if depth > 64:
            fail("JSON nesting depth exceeded")
        skip_ws()
        if pos >= n:
            fail("unexpected EOF")
        ch = s[pos]
        if ch == '"':
            return parse_str()
        if ch == '{':
            pos += 1
            skip_ws()
            obj = {}
            if pos < n and s[pos] == '}':
                pos += 1
                return obj
            while True:
                skip_ws()
                k = parse_str()
                if k in obj:
                    fail("duplicate JSON key: " + k)
                skip_ws()
                if pos >= n or s[pos] != ':':
                    fail("expected colon")
                pos += 1
                obj[k] = parse_val(depth + 1)
                skip_ws()
                if pos >= n:
                    fail("unterminated object")
                if s[pos] == '}':
                    pos += 1
                    return obj
                if s[pos] != ',':
                    fail("expected comma in object")
                pos += 1
        if ch == '[':
            pos += 1
            skip_ws()
            arr = []
            if pos < n and s[pos] == ']':
                pos += 1
                return arr
            while True:
                arr.append(parse_val(depth + 1))
                skip_ws()
                if pos >= n:
                    fail("unterminated array")
                if s[pos] == ']':
                    pos += 1
                    return arr
                if s[pos] != ',':
                    fail("expected comma in array")
                pos += 1
        if ch == 't':
            if s[pos:pos + 4] == "true":
                pos += 4
                return True
            fail("invalid literal")
        if ch == 'f':
            if s[pos:pos + 5] == "false":
                pos += 5
                return False
            fail("invalid literal")
        if ch == 'n':
            if s[pos:pos + 4] == "null":
                pos += 4
                return None
            fail("invalid literal")
        if ch == '-' or ch in "0123456789":
            return parse_int()
        fail("unexpected character in JSON")

    val = parse_val(0)
    skip_ws()
    if pos != n:
        fail("trailing garbage in JSON")
    return val


def canon_json_str(s):
    out = ['"']
    for ch in s:
        o = ord(ch)
        if ch == '"':
            out.append('\\"')
        elif ch == '\\':
            out.append('\\\\')
        elif ch == '\b':
            out.append('\\b')
        elif ch == '\f':
            out.append('\\f')
        elif ch == '\n':
            out.append('\\n')
        elif ch == '\r':
            out.append('\\r')
        elif ch == '\t':
            out.append('\\t')
        elif o < 32 or o > 126:
            out.append("\\u%04x" % o)
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def canon_json(v):
    if v is None:
        return "null"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        return canon_json_str(v)
    if isinstance(v, list):
        return "[" + ",".join(canon_json(x) for x in v) + "]"
    if isinstance(v, dict):
        items = []
        for k in sorted(v.keys()):
            items.append(canon_json_str(k) + ":" + canon_json(v[k]))
        return "{" + ",".join(items) + "}"
    fail("unsupported canonical JSON type")


# ---------------- Exact Rational Helpers ----------------

def is_strict_int(x):
    return type(x) is int


def parse_exact_rat(s, label):
    if type(s) is not str or not s:
        fail("expected rational string for " + label)
    if "." in s or "e" in s or "E" in s or " " in s:
        fail("malformed rational string for " + label)
    if "/" in s:
        parts = s.split("/")
        if len(parts) != 2:
            fail("invalid fraction syntax for " + label)
        a_str, b_str = parts[0], parts[1]
        if not a_str or not b_str:
            fail("empty numerator/denominator for " + label)
        if a_str[0] == "-":
            if len(a_str) == 1 or not a_str[1:].isdigit():
                fail("invalid numerator for " + label)
        elif not a_str.isdigit():
            fail("invalid numerator for " + label)
        if not b_str.isdigit():
            fail("invalid denominator for " + label)
        den = int(b_str)
        if den <= 0:
            fail("non-positive denominator for " + label)
        return Fraction(int(a_str), den)
    if s[0] == "-":
        if len(s) == 1 or not s[1:].isdigit():
            fail("invalid integer rational for " + label)
    elif not s.isdigit():
        fail("invalid integer rational for " + label)
    return Fraction(int(s), 1)


def frac_str(x):
    return str(x.numerator) if x.denominator == 1 else (str(x.numerator) + "/" + str(x.denominator))


# ---------------- Exact Rational Fourier-Motzkin Engine ----------------

def fm_rows_unsat(rows):
    """Exact rational Fourier-Motzkin elimination on rows (coeffs_tuple, bound, strict).
    Each row encodes sum_i coeffs[i] * x_i <= bound (or < bound if strict).
    """
    while True:
        reduced = {}
        for coeff, bound, strict in rows:
            scale = None
            for c in coeff:
                if c != 0:
                    scale = -c if c < 0 else c
                    break
            if scale is None:
                if bound < 0 or (strict and bound == 0):
                    return True
                continue
            key = tuple(c / scale for c in coeff)
            val = (bound / scale, not strict)  # False (strict) < True (weak)
            if key not in reduced or val < reduced[key]:
                reduced[key] = val
        if not reduced:
            return False
        ncols = len(next(iter(reduced)))
        # Exact equality elimination: if both key <= b1 and -key <= b2 with b1 + b2 <= 0
        eq_done = False
        for key in sorted(reduced.keys()):
            b1, w1 = reduced[key]
            nkey = tuple(-c for c in key)
            if nkey in reduced:
                b2, w2 = reduced[nkey]
                s = b1 + b2
                if s < 0 or (s == 0 and not (w1 and w2)):
                    return True
                if s == 0:
                    piv_j = -1
                    for idx in range(ncols):
                        if key[idx] != 0:
                            piv_j = idx
                            break
                    piv = key[piv_j]
                    nrows = []
                    for coeff, (bd, wk) in reduced.items():
                        cj = coeff[piv_j]
                        if cj == 0:
                            nrows.append((coeff[:piv_j] + coeff[piv_j + 1:], bd, not wk))
                        else:
                            fac = cj / piv
                            nc = tuple(coeff[i] - fac * key[i] for i in range(ncols) if i != piv_j)
                            nrows.append((nc, bd - fac * b1, not wk))
                    rows = nrows
                    eq_done = True
                    break
        if eq_done:
            continue
        best_j = 0
        best_cost = None
        for j in range(ncols):
            p = 0
            m = 0
            for k in reduced:
                if k[j] > 0:
                    p += 1
                elif k[j] < 0:
                    m += 1
            cost = p * m
            if best_cost is None or cost < best_cost:
                best_cost = cost
                best_j = j
                if cost == 0:
                    break
        pos = []
        neg = []
        nrows = []
        for coeff, (bd, wk) in reduced.items():
            head = coeff[best_j]
            tail = coeff[:best_j] + coeff[best_j + 1:]
            if head == 0:
                nrows.append((tail, bd, not wk))
            elif head > 0:
                pos.append((head, tail, bd, wk))
            else:
                neg.append((-head, tail, bd, wk))
        for a, x, p_bd, w in pos:
            for b, y, q_bd, v in neg:
                nc = tuple(b * x[i] + a * y[i] for i in range(len(x)))
                nrows.append((nc, b * p_bd + a * q_bd, not (w and v)))
        rows = nrows


def verify_descent_fm(H, M, short, long_thr):
    retained_margin = Fraction(41, 10)
    count = 0
    for mode in range(4):
        for j in range(-3, 4):
            for sign in (-1, 1):
                for large in (False, True):
                    if j == sign * (1 if large else 0) - (1 if sign < 0 else 0):
                        continue
                    delta = (Fraction(0), -short, long_thr, long_thr)[mode]
                    lo, margin = (
                        (Fraction(0), Fraction(0)),
                        (-short, -short),
                        (retained_margin, retained_margin),
                        (-retained_margin, Fraction(0)),
                    )[mode]
                    rows = [
                        ((Fraction(0), Fraction(-1)), -H - (9 if mode == 1 else 0), mode == 1),
                        ((Fraction(-1), Fraction(0)), -lo, mode != 3),
                        ((Fraction(1), Fraction(-1)), -margin, True),
                        ((Fraction(-sign), Fraction(-sign * j)), -M, True),
                        ((Fraction(sign), Fraction(sign * j)), 2 * H - M, True),
                    ]
                    if mode == 3:
                        rows.append(((Fraction(1), Fraction(0)), Fraction(0), True))
                        if j != -1:
                            continue
                    if large:
                        rows.append(((Fraction(-sign), Fraction(1 - sign * j)), -delta, True))
                    else:
                        rows.append(((Fraction(sign), Fraction(sign * j - 1)), delta, False))
                    if mode == 1:
                        opts = (
                            [((Fraction(1), Fraction(-1)), -short, True), ((Fraction(1), Fraction(j)), H, False)]
                            if sign == 1
                            else [((Fraction(-1), Fraction(0)), -short, True), ((Fraction(-1), Fraction(-j)), H, False)]
                        )
                        for opt in opts:
                            if not fm_rows_unsat(rows + [opt]):
                                fail("descent FM failed")
                            count += 1
                    else:
                        if not fm_rows_unsat(rows):
                            fail("descent FM failed")
                        count += 1
    return count


def verify_antipodes_fm(Q):
    H = 2 * Q
    gamma = Q - 21
    count = 0
    z0 = Fraction(0)
    z1 = Fraction(1)
    zm1 = Fraction(-1)
    for ci in range(3):
        for cj in range(3):
            for chi in range(2):
                for side in (-1, 1):
                    m = ci - cj - 2 * (1 - chi)
                    sg = 2 * chi - 1
                    h = Fraction(319 if side < 0 else 299, 10)
                    rows = [
                        ((z0, z0, z0, z0, z1), Fraction(20 if side < 0 else 18), False),
                        ((z0, z0, z0, z0, zm1), z0, False),
                        ((z0, z0, z1, zm1, zm1), H, False),
                        ((z0, z0, zm1, z1, zm1), H, False),
                        ((z0, z0, zm1, z1, Fraction(-m)), m * H - Q + 8, False),
                        ((z0, z0, z1, zm1, Fraction(m - 1)), Q + 8 - m * H, False),
                        ((Fraction(sg), Fraction(-sg), z0, z0, z0), 6 - Q, True),
                        ((Fraction(-sg), Fraction(sg), z0, z0, z0), 4 * Q - gamma, True),
                    ]
                    for idx, cnt in ((0, ci), (1, cj)):
                        for sgn in (1, -1):
                            r = [z0, z0, z0, z0, z0]
                            r[idx] = Fraction(sgn)
                            rows.append((tuple(r), H, False))
                        for low in (0, 1):
                            sgn = -1 if cnt + low >= 2 else 1
                            r = [z0, z0, z0, z0, z0]
                            r[idx] = Fraction(sgn)
                            r[idx + 2] = Fraction(-sgn)
                            r[4] = Fraction(sgn * low * side)
                            rows.append((tuple(r), -h - sgn * low * H, True))
                    if ci == 0 and cj == 0:
                        rows.append(((z0, z1, z0, z0, z0), -Q - 6, True))
                    if ci == 2 and cj == 2:
                        rows.append(((zm1, z0, z0, z0, z0), -Q - 6, True))
                    if not fm_rows_unsat(rows):
                        fail("antipodes FM failed")
                    count += 1
    return count


# ---------------- Exact Rational QF_LRA Block Verifier ----------------

def lin_add(a, b, sgn):
    res = dict(a)
    for k, v in b.items():
        nv = res.get(k, Fraction(0)) + sgn * v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def lin_scale(a, c):
    if c == 0:
        return {}
    return {k: v * c for k, v in a.items()}


def parse_lra_atom(tok, params):
    if tok in params:
        return params[tok]
    if "/" in tok:
        parts = tok.split("/")
        if len(parts) == 2 and parts[1].isdigit():
            a_s = parts[0]
            if a_s.isdigit() or (a_s.startswith("-") and a_s[1:].isdigit()):
                return Fraction(int(a_s), int(parts[1]))
    if tok.isdigit() or (tok.startswith("-") and len(tok) > 1 and tok[1:].isdigit()):
        return Fraction(int(tok), 1)
    return None


def eval_lra_arith(e, params):
    if type(e) is str:
        fv = parse_lra_atom(e, params)
        if fv is not None:
            return [([], {None: fv} if fv != 0 else {})]
        return [([], {e: Fraction(1)})]
    if type(e) is not list or not e:
        fail("malformed LRA arithmetic AST")
    op = e[0]
    if op == "+":
        br = [([], {})]
        for arg in e[1:]:
            ab = eval_lra_arith(arg, params)
            br = [(g1 + g2, lin_add(l1, l2, 1)) for g1, l1 in br for g2, l2 in ab]
        return br
    if op == "-":
        if len(e) == 2:
            return [(g, lin_scale(l, Fraction(-1))) for g, l in eval_lra_arith(e[1], params)]
        br = eval_lra_arith(e[1], params)
        for arg in e[2:]:
            ab = eval_lra_arith(arg, params)
            br = [(g1 + g2, lin_add(l1, l2, -1)) for g1, l1 in br for g2, l2 in ab]
        return br
    if op == "*":
        br = [([], {None: Fraction(1)})]
        for arg in e[1:]:
            ab = eval_lra_arith(arg, params)
            nb = []
            for g1, l1 in br:
                for g2, l2 in ab:
                    if set(l1.keys()) <= {None}:
                        nb.append((g1 + g2, lin_scale(l2, l1.get(None, Fraction(0)))))
                    elif set(l2.keys()) <= {None}:
                        nb.append((g1 + g2, lin_scale(l1, l2.get(None, Fraction(0)))))
                    else:
                        fail("nonlinear product in LRA")
            br = nb
        return br
    if op == "/":
        if len(e) != 3:
            fail("malformed division in LRA")
        a_br = eval_lra_arith(e[1], params)
        b_br = eval_lra_arith(e[2], params)
        nb = []
        for g1, l1 in a_br:
            for g2, l2 in b_br:
                if set(l2.keys()) > {None} or None not in l2 or l2[None] == 0:
                    fail("non-constant or zero divisor in LRA")
                nb.append((g1 + g2, lin_scale(l1, Fraction(1) / l2[None])))
        return nb
    if op == "ite":
        if len(e) != 4:
            fail("malformed ite in LRA")
        ct = eval_lra_bool(e[1], params, False)
        cf = eval_lra_bool(e[1], params, True)
        tb = eval_lra_arith(e[2], params)
        fb = eval_lra_arith(e[3], params)
        out = []
        for cg in ct:
            for g, l in tb:
                out.append((cg + g, l))
        for cg in cf:
            for g, l in fb:
                out.append((cg + g, l))
        return out
    fail("unknown LRA arithmetic op: " + str(op))


def eval_lra_bool(e, params, neg):
    if type(e) is not list or not e:
        fail("malformed LRA boolean AST")
    op = e[0]
    if op == "not":
        if len(e) != 2:
            fail("malformed not in LRA")
        return eval_lra_bool(e[1], params, not neg)
    if op == "and":
        if not neg:
            dnf = [[]]
            for arg in e[1:]:
                sub = eval_lra_bool(arg, params, False)
                dnf = [a + b for a in dnf for b in sub]
            return dnf
        out = []
        for arg in e[1:]:
            out.extend(eval_lra_bool(arg, params, True))
        return out
    if op == "or":
        if not neg:
            out = []
            for arg in e[1:]:
                out.extend(eval_lra_bool(arg, params, False))
            return out
        dnf = [[]]
        for arg in e[1:]:
            sub = eval_lra_bool(arg, params, True)
            dnf = [a + b for a in dnf for b in sub]
        return dnf
    if op in ("<", "<=", ">", ">=", "="):
        if len(e) != 3:
            fail("malformed comparison in LRA")
        lhs = eval_lra_arith(e[1], params)
        rhs = eval_lra_arith(e[2], params)
        eff = op
        if neg:
            eff = {"<": ">=", "<=": ">", ">": "<=", ">=": "<", "=": "!="}[op]
        out = []
        for g1, l1 in lhs:
            for g2, l2 in rhs:
                d = lin_add(l1, l2, -1)
                if eff == "<":
                    out.append(g1 + g2 + [(d, True)])
                elif eff == "<=":
                    out.append(g1 + g2 + [(d, False)])
                elif eff == ">":
                    out.append(g1 + g2 + [(lin_scale(d, Fraction(-1)), True)])
                elif eff == ">=":
                    out.append(g1 + g2 + [(lin_scale(d, Fraction(-1)), False)])
                elif eff == "=":
                    out.append(g1 + g2 + [(d, False), (lin_scale(d, Fraction(-1)), False)])
                elif eff == "!=":
                    out.append(g1 + g2 + [(d, True)])
                    out.append(g1 + g2 + [(lin_scale(d, Fraction(-1)), True)])
        return out
    fail("unknown LRA boolean op: " + str(op))


def constraints_to_rows(cons, vlist):
    vset = set(vlist)
    rows = []
    for lf, st in cons:
        for k in lf:
            if k is not None and k not in vset:
                fail("unknown LRA symbol: " + str(k))
        coeff = tuple(lf.get(v, Fraction(0)) for v in vlist)
        bound = -lf.get(None, Fraction(0))
        rows.append((coeff, bound, st))
    return rows


def verify_lra_blocks(blocks, params):
    if type(blocks) is not list or len(blocks) != 45:
        fail("expected 45 LRA margin blocks")
    total_leaves = 0
    for idx, blk in enumerate(blocks, 1):
        if type(blk) is not dict or blk.get("id") != idx:
            fail("invalid LRA block id")
        vlist = blk.get("vars")
        asserts = blk.get("asserts")
        if type(vlist) is not list or type(asserts) is not list:
            fail("invalid LRA block structure")
        simple = []
        comp = []
        for a in asserts:
            d = eval_lra_bool(a, params, False)
            if len(d) == 1:
                simple.extend(d[0])
            else:
                comp.append(d)
        comp.sort(key=len)
        leaves = 0

        def solve_rec(cur, ci):
            nonlocal leaves
            if ci == len(comp):
                leaves += 1
                return fm_rows_unsat(constraints_to_rows(cur, vlist))
            for disj in comp[ci]:
                nc = cur + disj
                if fm_rows_unsat(constraints_to_rows(nc, vlist)):
                    leaves += 1
                    continue
                if not solve_rec(nc, ci + 1):
                    return False
            return True

        ok = fm_rows_unsat(constraints_to_rows(simple, vlist))
        if ok:
            leaves = 1
        else:
            ok = solve_rec(simple, 0)
        if not ok:
            fail("LRA block failed UNSAT: " + str(blk.get("name")))
        total_leaves += leaves
    return len(blocks), total_leaves


# ---------------- Main Certificate Replay ----------------

def verify_certificate_obj(data, run_lra=True):
    if type(data) is not dict:
        fail("root JSON must be object")
    req_top = {
        "schema_version", "world_record_id", "constant_id", "bound_type",
        "unconditional", "sota_reference", "upstream_bridge", "parameters",
        "lra_margin_blocks",
    }
    if set(data.keys()) != req_top:
        fail("top-level schema keys mismatch")
    if data["schema_version"] != EXPECTED_SCHEMA:
        fail("schema_version mismatch")
    if data["world_record_id"] != "WR88":
        fail("world_record_id mismatch")
    if data["constant_id"] != "C_95a":
        fail("constant_id mismatch")
    if data["bound_type"] != "upper":
        fail("bound_type mismatch")
    if data["unconditional"] is not False:
        fail("unconditional must be false for bridged C_95a certificate")

    sota_sha = sha256_hex(canon_json(data["sota_reference"]).encode("utf-8"))
    if sota_sha != EXPECTED_SOTA_SHA256:
        fail("sota_reference SHA-256 mismatch")
    bridge_sha = sha256_hex(canon_json(data["upstream_bridge"]).encode("utf-8"))
    if bridge_sha != EXPECTED_BRIDGE_SHA256:
        fail("upstream_bridge SHA-256 mismatch")
    lra_sha = sha256_hex(canon_json(data["lra_margin_blocks"]).encode("utf-8"))
    if lra_sha != EXPECTED_LRA_SHA256:
        fail("lra_margin_blocks SHA-256 mismatch")

    p = data["parameters"]
    if type(p) is not dict:
        fail("parameters must be object")
    req_p = {
        "quarter", "radius", "anchor_den", "anchor", "anchor_mid",
        "k_split", "overrun_eps", "odd", "steps", "short", "long",
        "junction", "aux_price_tight", "aux_price_formula",
        "bound", "gain_over_249_200", "gain_over_sota",
    }
    if set(p.keys()) != req_p:
        fail("parameter keys mismatch")

    checks = {}

    def chk(cat, cond, msg):
        if not cond:
            fail(cat + ": " + msg)
        checks[cat] = checks.get(cat, 0) + 1

    Q = parse_exact_rat(p["quarter"], "quarter")
    T = p["radius"]
    anchor_den = p["anchor_den"]
    anchor = p["anchor"]
    anchor_mid = p["anchor_mid"]
    k_split = parse_exact_rat(p["k_split"], "k_split")
    eps = parse_exact_rat(p["overrun_eps"], "overrun_eps")
    n = p["odd"]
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
    q = Q - 4
    M = Q - 12
    a = Q - 2
    gamma = Q - 21
    sota_bound = parse_exact_rat(data["sota_reference"]["live_main_bound"], "live_main_bound")

    # 1. Ratio & strict SOTA improvement
    chk("ratio", (N + Q - 1) / N == bound, "bound formula mismatch")
    chk("ratio", bound < sota_bound < Fraction(249, 200), "must strictly beat live SOTA and 249/200")
    chk("ratio", Fraction(249, 200) - bound == gain_xu and gain_xu > 0, "gain_over_249_200 mismatch")
    chk("ratio", sota_bound - bound == gain_sota and gain_sota > 0, "gain_over_sota mismatch")
    chk("ratio", Q > Fraction(49, 1) and Q < Fraction(50, 1), "Q domain")
    chk("anchors", k_split > 0, "k_split must be positive")
    chk("anchors", k_split >= Fraction(418, 10), "k_split below supported 418/10 threshold")

    # 2. Strip & short-side exclusion
    chk("strip", is_strict_int(T) and T == 42 and T + 2 * gamma == H, "T and gamma relation")
    chk("strip", Q - 4 - T > 0 and H - (Q - 4 - T) <= H - T + q - 6, "short-side separation")
    chk("strip", (Q + 2) / 2 + 2 < Q - 10 and 4 + T < Q and T <= Q - 7, "short-side bounds")

    # 3. Both 47-edge odd cycles
    chk("cycles", is_strict_int(n) and 2 * n + 1 == 47 and 0 < q / n <= 2, "odd cycle parameter")
    cycle = [Fraction(2), a]
    for j in range(n):
        cycle.append(a - (j + 1) * q / n - Q)
        cycle.append(a - (j + 1) * q / n)
    rev_cycle = [-x for x in reversed(cycle)]
    for path in (cycle, rev_cycle):
        chk("cycles", path[0] == path[-1] and all(2 <= abs(x) <= a for x in path), "cycle label range")
        diffs = [path[i + 1] - path[i] for i in range(len(path) - 1)]
        chk("cycles", diffs.count(q) == 1 and sum(x % H for x in diffs) == 46 * Q, "cycle winding sum")
        for i in range(len(path) - 1):
            x, y = path[i], path[i + 1]
            chk("cycles", y - x == q or (x * y < 0 and Q <= abs(x - y) <= Q + 2), "cycle edge length")

    # 4. Moving anchors (step = 1/anchor_den)
    chk("anchors", is_strict_int(anchor_den) and anchor_den > 0, "anchor_den positive int")
    chk("anchors", type(anchor) is list and len(anchor) == 3 and all(is_strict_int(x) for x in anchor), "anchor triple")
    chk("anchors", is_strict_int(anchor_mid), "anchor_mid int")
    left, right, rad = anchor[0], anchor[1], anchor[2]
    left_edge = Fraction(left, anchor_den)
    right_edge = Fraction(right, anchor_den)
    radius = Fraction(rad, anchor_den)
    mid_edge = Fraction(anchor_mid, anchor_den)
    step = Fraction(1, anchor_den)
    max_gap = Fraction(229, 10)

    chk("anchors", left_edge < right_edge and 2 * anchor_mid == left + right, "anchor ordering and exact midpoint")
    chk("anchors", 0 <= left_edge - 2 <= radius, "left anchor reach")
    chk("anchors", max_gap + step / 2 <= radius, "rounding radius coverage")
    chk("anchors", 0 <= a + 1 - right_edge <= radius, "right anchor reach")
    chk("anchors", 2 * radius + step + 2 * T + 12 < H + T, "four-cycle anchor consistency")
    chk("anchors", 2 * Fraction(23) + step + k_split + 12 < H, "radius-23 transition below k_split")
    chk("anchors", 0 < eps < Fraction(1, 2) and T + 8 - Q <= eps, "full-period overrun bound")
    chk("anchors", 0 <= a - mid_edge <= radius and 0 <= mid_edge - 3 <= radius, "junction midpoint anchor reach")
    chk("anchors", right_edge - left_edge <= radius, "anchor interval diameter <= radius")
    chk("anchors", (left_edge - 2) + (right_edge - left_edge) <= 25, "outer anchor sum <= 25 (left)")
    chk("anchors", (a + 1 - right_edge) + (right_edge - left_edge) <= 25, "outer anchor sum <= 25 (right)")
    chk("anchors", (a - 4) <= 2 * radius, "non-extreme retained span <= 2*radius")
    chk("anchors", left_edge - Fraction(239, 10) <= Fraction(11, 10), "left side-interval distance <= 1.1")
    chk("anchors", (a + 1 - Fraction(219, 10)) - right_edge <= Fraction(11, 10), "right side-interval distance <= 1.1")

    # 5. Orientation & strict rise
    for k in (0, T):
        W = H + k
        A = Fraction(k, 2) + 3
        b = Fraction(k, 2) + 8
        chk("anchors", 40 + 2 * k + 16 < W and radius + A < W / 2, "anchor lift uniqueness")
        chk("anchors", q + 4 * A <= W + eps and q + 2 * b == W - M, "three-anchor full increment")
        chk("orientation", 2 * b < 2 * M and Fraction(75, 2) < M and 2 * b < M + 21, "orientation separation")
        chk("orientation", k + 8 < M + Fraction(121, 10) and W - 3 * Q + 12 < long_thr, "orientation long threshold")
        chk("orientation", M + Fraction(2, 10) + Fraction(46, 10) - Fraction(78, 10) < 35, "junction bound < 35")
        chk("orientation", W / 2 - k - junction == M - b + Fraction(1, 5), "junction exact identity")
        chk("orientation", q + 1 + 3 * A - W / 2 <= k + 8, "junction lower bound")
        for v in (
            Fraction(2409, 100) + 2 + 2 * b + Fraction(k, 2),
            max(Fraction(27), Fraction(2409, 100) + 8) + k + b,
            Fraction(2209, 100) + k + 10 + b,
            25 + 3 * A,
        ):
            chk("rise", v - M < W / 2, "strict rise cross bound")
    chk("orientation", q - Fraction(219, 10) <= Fraction(2409, 100) and q - Fraction(239, 10) <= Fraction(2209, 100), "rise complement bounds")
    chk("orientation", 2 * (50 + Fraction(121, 10)) < H + 29 and 2 * q - Fraction(121, 10) > 50 + Fraction(121, 10), "large discrepancy wrap")
    chk("orientation", 40 < Q - 8 and 40 - M < short < 9, "short threshold")
    chk("orientation", Fraction(379, 10) < M and Fraction(71, 2) < M, "beta range vs M")
    chk("orientation", Fraction(401, 100) < long_thr < M and long_thr == Fraction(41, 10), "long threshold range")
    chk("orientation", Q - 48 + 42 + 2 == q and Q - 48 + long_thr + 4 <= H - q and a > 47, "retained descent T2")
    chk("orientation", M + Fraction(1, 5) < q - Fraction(46, 10) and q - 6 > 35 and H + q < N - a, "sharp junction inequalities")
    chk("orientation", Q - 10 > Fraction(398, 10) and M > Fraction(378, 10), "representative change margins")

    # 6. Inset
    chk("inset", Q + 24 < (Q - 12) + (Q - 13) and 3 * Q - 27 > H + 20, "additional label separation")
    for f in (Fraction(2, 3), Fraction(2)):
        r = 2 - f
        chk("inset", 4 + 2 * max(f, r) <= 7 + f / 2, "inset 1")
        chk("inset", 4 * f + r <= 8 and 2 * f <= 2 + f, "inset 2")
        chk("inset", 17 + f / 2 <= 18 and 17 + f / 2 + r <= 21 - f, "inset 3")

    # 7. Winding grid (48 labels)
    chk("grid", type(steps) is list and len(steps) == n and all(is_strict_int(x) and 199 <= x <= 200 for x in steps), "grid steps format")
    chk("grid", steps[0] == 200 and steps[1] == 200 and steps[-1] == 200 and steps[-2] == 200, "outer two edges length 2")
    half = [Fraction(2)]
    for x in steps:
        half.append(half[-1] + Fraction(x, 100))
    chk("grid", half[-1] == a and steps == list(reversed(steps)), "grid symmetry and endpoint")
    grid = [x - Q for x in half] + half

    def g(idx):
        return grid[idx % 48] + (idx // 48) * H

    for i in range(48):
        chk("grid", g(i + 24) - g(i) == Q and g(i + 48) - g(i) == H, "grid half/full period")
        chk("grid", g(i + 23) - g(i) >= Q - 2 or g(i + 23) - g(i) == q, "grid 23-step lower bound")
        chk("grid", g(i + 15) - g(i) <= 32, "grid 15-step spread")
        for j in range(24, 46):
            chk("grid", Q <= g(i + j) - g(i) <= H, "grid forward arc")
        t_v, v_v = grid[i], grid[(i + 1) % 48]
        s_v, u_v = grid[(i + 24) % 48], grid[(i + 25) % 48]
        if t_v * v_v > 0:
            S_v = max(abs(s_v), abs(u_v))
            chk("grid", S_v == a or 4 <= S_v <= Q - 4, "grid antipode S range")
            chk("grid", min(abs(s_v), abs(u_v)) >= 6 or max(abs(s_v), abs(u_v)) <= 6, "grid antipode 6 boundary")
            if 5 <= S_v <= Q - 4:
                chk("grid", 4 <= min(abs(t_v), abs(v_v)) <= max(abs(t_v), abs(v_v)) <= a - 2, "grid retained interior")
            if 19 < S_v < 21:
                chk("grid", abs(v_v - t_v) == 2, "grid length-2 edge for 19<S<21")
        else:
            chk("grid", abs(t_v) == abs(v_v) and abs(t_v) in (2, a), "grid junction symmetry")

    # 8. Tests, trials, terminal
    chk("tests", T + 14 < 2 * gamma and T + junction < 2 * (Q - 19) and gamma > 27, "test gap margins")
    chk("tests", 20 + junction < Q - 10 and 18 + junction < M, "exit junction margins")
    chk("tests", Q - 18 > Fraction(319, 10) > 30 and Q - 20 > Fraction(299, 10) > 28, "h_f thresholds")
    chk("tests", 74 + 28 < H + 17, "extra label a'=S+2 separation")
    for f in (Fraction(0), Fraction(2)):
        r = 2 - f
        for B, P_v, lo, hi in (
            (Fraction(12), Fraction(18), Fraction(-4), Fraction(4)),
            (18 + r, Fraction(20), Fraction(0), Fraction(2)),
            (12 + r, Fraction(19), Fraction(-4), Fraction(4)),
            (18 + r, Fraction(21), Fraction(2), Fraction(4)),
        ):
            chk("tests", B + f - P_v <= lo and hi <= P_v - 4, "T2 table")
        chk("tests", 34 + f <= 40 - 2 * f and 17 + f / 2 + r <= 19, "boundary trial sum")
        chk("tests", 21 - f - 17 >= f and 8 + f + 9 <= 19, "boundary trial split")
        for shift in (28, 32):
            for x in (Fraction(-19), -17 - r, H - 17 - 2 * f, H - 17 - f):
                chk("trials", 44 <= abs(x - shift) <= 56, "auxiliary label distance")
    price = min(Fraction(42), H - 58)
    chk("trials", price == aux_price_formula and H - price < 17 + price and 19 < price, "auxiliary exclusion price")
    chk("trials", aux_price_tight == Fraction(2099, 50) and aux_price_formula <= aux_price_tight, "tight price relation")
    chk("terminal", Q - 20 > gamma and Q + 2 < 2 * gamma and Q - 18 > 31, "terminal gaps")
    chk("terminal", T + junction < 62 and H + T < N - Q, "terminal jump and width")

    # 9. Exact rational Fourier-Motzkin: descent (99) & antipodes (36)
    n_desc = verify_descent_fm(H, M, short, long_thr)
    chk("descent", n_desc == 99, "expected 99 descent FM proofs")
    n_anti = verify_antipodes_fm(Q)
    chk("antipodes", n_anti == 36, "expected 36 antipode FM proofs")

    # 10. Exact rational Fourier-Motzkin: all 45 QF_LRA margin blocks at BOTH tight & formula prices!
    n_lra_tight, leaves_tight = 0, 0
    n_lra_form, leaves_form = 0, 0
    if run_lra:
        p_tight = {"Q": Q, "LONG": long_thr, "EPS": eps, "PRICE": aux_price_tight, "K_SPLIT": k_split}
        p_form = {"Q": Q, "LONG": long_thr, "EPS": eps, "PRICE": aux_price_formula, "K_SPLIT": k_split}
        n_lra_tight, leaves_tight = verify_lra_blocks(data["lra_margin_blocks"], p_tight)
        n_lra_form, leaves_form = verify_lra_blocks(data["lra_margin_blocks"], p_form)
        chk("lra_tight", n_lra_tight == 45, "45 tight LRA blocks")
        chk("lra_formula", n_lra_form == 45, "45 formula LRA blocks")

    return {
        "Q": Q,
        "bound": bound,
        "sota_bound": sota_bound,
        "gain_xu": gain_xu,
        "gain_sota": gain_sota,
        "checks": checks,
        "total_checks": sum(checks.values()),
        "n_desc": n_desc,
        "n_anti": n_anti,
        "n_lra_tight": n_lra_tight,
        "leaves_tight": leaves_tight,
        "n_lra_form": n_lra_form,
        "leaves_form": leaves_form,
        "sota_sha": sota_sha,
        "bridge_sha": bridge_sha,
        "lra_sha": lra_sha,
    }


def run_negative_controls(data):
    def expect_reject(tag, fn):
        try:
            fn()
        except VerificationError:
            return
        fail("negative control FAILED to reject: " + tag)

    # 1-18: Parameter mutations
    param_muts = [
        ("quarter_50", "quarter", "50"),
        ("quarter_4990", "quarter", "499/10"),
        ("radius_41", "radius", 41),
        ("radius_43", "radius", 43),
        ("odd_22", "odd", 22),
        ("long_4", "long", "4"),
        ("long_5", "long", "5"),
        ("short_2", "short", "2"),
        ("short_10", "short", "10"),
        ("junction_20", "junction", "20"),
        ("bound_sota", "bound", "24895/19996"),
        ("gain_sota_zero", "gain_over_sota", "0"),
        ("anchor_rad_hi", "anchor", [24900, 26010, 22920]),
        ("anchor_left_hi", "anchor", [24920, 26010, 22905]),
        ("k_split_hi", "k_split", "419/10"),
        ("k_split_low", "k_split", "0/1"),
        ("overrun_eps_lo", "overrun_eps", "1/100"),
        ("steps_all_200", "steps", [200] * 23),
        ("steps_mid_199", "steps", [200, 200, 200, 199, 199, 199, 200, 200, 199, 200, 200, 199, 200, 200, 199, 200, 200, 199, 199, 199, 200, 200, 200]),
    ]
    for tag, key, val in param_muts:
        mut = copy.deepcopy(data)
        mut["parameters"][key] = val
        expect_reject(tag, lambda m=mut: verify_certificate_obj(m, run_lra=False))

    # 19: sota_reference tampering
    m19 = copy.deepcopy(data)
    m19["sota_reference"]["live_main_bound"] = "24854/19964"
    expect_reject("sota_tamper", lambda: verify_certificate_obj(m19, run_lra=False))

    # 20: upstream_bridge tampering
    m20 = copy.deepcopy(data)
    m20["upstream_bridge"]["license_audit"] = "tampered"
    expect_reject("bridge_tamper", lambda: verify_certificate_obj(m20, run_lra=False))

    # 21: lra_margin_blocks tampering
    m21 = copy.deepcopy(data)
    m21["lra_margin_blocks"][0]["name"] = "tampered"
    expect_reject("lra_tamper", lambda: verify_certificate_obj(m21, run_lra=False))

    # 22: unconditional=True spoof
    m22 = copy.deepcopy(data)
    m22["unconditional"] = True
    expect_reject("unconditional_spoof", lambda: verify_certificate_obj(m22, run_lra=False))

    # 24: LRA block direct failure (e.g. eps too small on Block 19)
    expect_reject(
        "lra_block19_fail",
        lambda: verify_lra_blocks(
            data["lra_margin_blocks"],
            {"Q": Fraction(4991, 100), "LONG": Fraction(41, 10), "EPS": Fraction(1, 100), "PRICE": Fraction(2091, 50), "K_SPLIT": Fraction(418, 10)},
        ),
    )

    # 25: LRA block direct failure when K_SPLIT lowered to 0 (Block 44 negative period becomes SAT)
    expect_reject(
        "lra_block44_ksplit_fail",
        lambda: verify_lra_blocks(
            data["lra_margin_blocks"],
            {"Q": Fraction(4991, 100), "LONG": Fraction(41, 10), "EPS": Fraction(9, 100), "PRICE": Fraction(2091, 50), "K_SPLIT": Fraction(0, 1)},
        ),
    )

    # 26: Float-in-JSON strict parser rejection
    expect_reject("json_float_reject", lambda: parse_strict_json(b'{"a": 1.5}'))

    return 26


def main():
    if len(sys.argv) != 2:
        print("REJECTED: usage: verify_c95a_ub_independent.py <cert.json>")
        return 1
    cert_path = Path(sys.argv[1])
    try:
        raw = cert_path.read_bytes()
    except OSError as exc:
        print("REJECTED: cannot read certificate: " + str(exc))
        return 1
    try:
        cert_sha = sha256_hex(raw)
        data = parse_strict_json(raw)
        res = verify_certificate_obj(data, run_lra=True)
        n_nc = run_negative_controls(data)
    except VerificationError as exc:
        print("REJECTED: " + str(exc))
        return 1
    except Exception as exc:
        print("REJECTED: unexpected_error: " + type(exc).__name__ + ": " + str(exc))
        return 1

    print("STATUS: VERIFIED")
    print("WORLD_RECORD: WR88")
    print("CONSTANT: C_95a (upper, unconditional=false, Apache-2.0+MIT bridge)")
    print("CERT_SHA256: " + cert_sha)
    print("SOTA_SHA256: " + res["sota_sha"])
    print("BRIDGE_SHA256: " + res["bridge_sha"])
    print("LRA_SHA256: " + res["lra_sha"])
    print("QUARTER_Q: " + frac_str(res["Q"]))
    print("CERTIFIED_BOUND: C_95a <= " + frac_str(res["bound"]))
    print("LIVE_SOTA_BOUND: " + frac_str(res["sota_bound"]))
    print("GAIN_OVER_249_200: " + frac_str(res["gain_xu"]))
    print("GAIN_OVER_SOTA: " + frac_str(res["gain_sota"]))
    print("TOTAL_EXACT_CHECKS: " + str(res["total_checks"]))
    print(
        "FM_PROOFS: descent="
        + str(res["n_desc"])
        + " antipodes="
        + str(res["n_anti"])
        + " lra_tight="
        + str(res["n_lra_tight"])
        + "("
        + str(res["leaves_tight"])
        + ") lra_formula="
        + str(res["n_lra_form"])
        + "("
        + str(res["leaves_form"])
        + ")"
    )
    print("BUILTIN_NEGATIVE_CONTROLS: " + str(n_nc) + "/" + str(n_nc) + " REJECTED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
