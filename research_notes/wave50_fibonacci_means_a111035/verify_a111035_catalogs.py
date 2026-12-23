#!/usr/bin/env python3
"""Independent verifier for the bundled OEIS A111035 catalogues (release v2.28).

A111035 = { m >= 1 : m | F_{m+2} - 1 }, where F is the Fibonacci sequence with
F_0 = 0, F_1 = 1.  Equivalently m divides sum_{k=1..m} F_k, because
sum_{k=1..m} F_k = F_{m+2} - 1.

Every bundled entry of every catalogue is re-decided here from scratch, in exact
integer arithmetic, by TWO independent O(log k) algorithms that share no code
path beyond Python's own big integers:

  * engine A -- binary powering of the Fibonacci matrix Q = [[1,1],[1,0]]
    modulo m, using  Q^k = [[F_{k+1}, F_k], [F_k, F_{k-1}]];
  * engine B -- the fast-doubling recursion
        F(2n)   = F(n) * (2*F(n+1) - F(n)),
        F(2n+1) = F(n)^2 + F(n+1)^2,
    evaluated modulo m.

The two engines must agree on every residue; a disagreement is reported as a
failure rather than silently resolved.  Primality of the factorisation primes is
re-decided by a deterministic Miller-Rabin over the first 12 prime bases, which
is proven correct for every n < 3.3 * 10^24 and therefore covers every value
appearing in these catalogues.

No `assert` statement is used anywhere, so the checks are unaffected by running
the interpreter with -O.  Exit status 0 means every check passed.

Usage:  python3 verify_a111035_catalogs.py [catalogues_dir]
"""

import csv
import os
import sys

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


# --------------------------------------------------------------------------
# engine A: modular powering of the Fibonacci matrix
# --------------------------------------------------------------------------
def _mat_mul(a, b, m):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return ((a0 * b0 + a1 * b2) % m,
            (a0 * b1 + a1 * b3) % m,
            (a2 * b0 + a3 * b2) % m,
            (a2 * b1 + a3 * b3) % m)


def fib_mod_matrix(k, m):
    """F_k mod m by binary powering of Q = [[1,1],[1,0]].  O(log k) products."""
    if m == 1:
        return 0
    result = (1 % m, 0, 0, 1 % m)
    base = (1 % m, 1 % m, 1 % m, 0)
    e = k
    while e > 0:
        if e & 1:
            result = _mat_mul(result, base, m)
        base = _mat_mul(base, base, m)
        e >>= 1
    return result[1]


# --------------------------------------------------------------------------
# engine B: fast doubling
# --------------------------------------------------------------------------
def _fib_pair(n, m):
    """Return (F_n mod m, F_{n+1} mod m) by fast doubling."""
    if n == 0:
        return (0, 1 % m)
    a, b = _fib_pair(n >> 1, m)
    c = (a * ((2 * b - a) % m)) % m
    d = (a * a + b * b) % m
    if n & 1:
        return (d, (c + d) % m)
    return (c, d)


def fib_mod_doubling(k, m):
    """F_k mod m by fast doubling.  Independent of fib_mod_matrix."""
    if m == 1:
        return 0
    return _fib_pair(k, m)[0]


# --------------------------------------------------------------------------
# membership test, decided twice
# --------------------------------------------------------------------------
class Checker(object):
    def __init__(self):
        self.failures = []
        self.engine_disagreements = 0
        self.membership_calls = 0
        self.cache = {}

    def in_a111035(self, m, where):
        """True iff m | F_{m+2} - 1, decided independently by both engines."""
        if m in self.cache:
            return self.cache[m]
        if m < 1:
            self.cache[m] = False
            return False
        self.membership_calls += 1
        ra = fib_mod_matrix(m + 2, m)
        rb = fib_mod_doubling(m + 2, m)
        if ra != rb:
            self.engine_disagreements += 1
            self.failures.append(
                '%s: engine disagreement on m=%d (matrix=%d, doubling=%d)'
                % (where, m, ra, rb))
        verdict = (ra == 1 % m)
        self.cache[m] = verdict
        return verdict

    def want(self, condition, message):
        if not condition:
            self.failures.append(message)
        return bool(condition)


def is_prime(n):
    """Deterministic Miller-Rabin for n < 3.3e24 (first 12 prime bases)."""
    if n < 2:
        return False
    for p in MR_BASES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True


def exact_isqrt(n):
    """Exact integer square root, float-seeded then corrected both ways."""
    if n < 0:
        return -1
    r = int(n ** 0.5)
    while r > 0 and r * r > n:
        r -= 1
    while (r + 1) * (r + 1) <= n:
        r += 1
    return r


def read_csv(path):
    with open(path, 'r', encoding='utf-8', newline='') as handle:
        return list(csv.DictReader(handle))


# --------------------------------------------------------------------------
# per-catalogue checks
# --------------------------------------------------------------------------
def check_class1(ck, rows):
    print('[1/5] class-1 catalogue (m = 1 mod 24): %d entries' % len(rows))
    seen = set()
    for row in rows:
        m = int(row['m'])
        tag = 'class1 m=%d' % m
        ck.want(m not in seen, tag + ': duplicate entry')
        seen.add(m)
        ck.want(ck.in_a111035(m, tag), tag + ': NOT a member of A111035')
        ck.want(m % 24 == 1, tag + ': m mod 24 = %d, expected 1' % (m % 24))
        ck.want(len(str(m)) == int(row['digits']), tag + ': wrong digit count')
        product = 1
        for part in row['factorization'].split(' * '):
            part = part.strip()
            if part == '1':
                continue
            if '^' in part:
                base, exponent = part.split('^')
                base, exponent = int(base), int(exponent)
            else:
                base, exponent = int(part), 1
            ck.want(is_prime(base), tag + ': factor %d is not prime' % base)
            product *= base ** exponent
        ck.want(product == m, tag + ': factorisation product %d != m' % product)
    print('      -> %d distinct members, all re-verified' % len(seen))
    return seen


def check_pairs(ck, rows):
    print('[2/5] (odd, even) consecutive pairs: %d entries' % len(rows))
    members = set()
    new_count = 0
    nonsquare_new = 0
    for row in rows:
        odd_m, even_m = int(row['odd_member']), int(row['even_member'])
        tag = 'pair (%d, %d)' % (odd_m, even_m)
        ck.want(even_m == odd_m + 1, tag + ': not consecutive')
        ck.want(odd_m % 2 == 1 and even_m % 2 == 0, tag + ': wrong parity ordering')
        ck.want(ck.in_a111035(odd_m, tag), tag + ': odd member NOT in A111035')
        ck.want(ck.in_a111035(even_m, tag), tag + ': even member NOT in A111035')
        root = exact_isqrt(even_m)
        is_square = (root * root == even_m)
        ck.want((row['even_shape'] == 'square') == is_square,
                tag + ': even_shape tag "%s" is wrong' % row['even_shape'])
        if is_square:
            ck.want(int(row['lambda_if_square']) == root,
                    tag + ': lambda_if_square != isqrt(even_member)')
        expected = 'new' if odd_m > 262000000 else 'known'
        ck.want(row['novelty'] == expected,
                tag + ': novelty tag "%s" is wrong' % row['novelty'])
        if row['novelty'] == 'new':
            new_count += 1
            if not is_square:
                nonsquare_new += 1
        members.add(odd_m)
        members.add(even_m)
    print('      -> %d new (beyond 2.62e8), of which %d non-square'
          % (new_count, nonsquare_new))
    ck.want(new_count == 279,
            'pair catalogue: expected 279 new pairs, got %d' % new_count)
    ck.want(nonsquare_new == 125,
            'pair catalogue: expected 125 new non-square pairs, got %d' % nonsquare_new)
    return members


def check_square_pairs(ck, rows):
    print('[3/5] square-family pairs (lambda^2 - 1, lambda^2): %d entries' % len(rows))
    members = set()
    for row in rows:
        lam = int(row['lambda'])
        big_m = int(row['M_equals_lambda_squared'])
        tag = 'square pair lambda=%d' % lam
        ck.want(lam * lam == big_m, tag + ': M != lambda^2')
        ck.want(lam % 12 == 0, tag + ': lambda mod 12 = %d, expected 0' % (lam % 12))
        ck.want(int(row['M_minus_1']) == big_m - 1, tag + ': M_minus_1 column is wrong')
        ck.want(ck.in_a111035(big_m, tag), tag + ': M NOT in A111035')
        ck.want(ck.in_a111035(big_m - 1, tag), tag + ': M - 1 NOT in A111035')
        members.add(big_m)
        members.add(big_m - 1)
    print('      -> lambda range %d..%d, max M = %d'
          % (int(rows[0]['lambda']), int(rows[-1]['lambda']),
             int(rows[-1]['M_equals_lambda_squared'])))
    return members


def check_class15(ck, rows):
    print('[4/5] class-15 catalogue (m = 15 mod 24): %d entries' % len(rows))
    members = set()
    for row in rows:
        m = int(row['m'])
        tag = 'class15 m=%d' % m
        ck.want(ck.in_a111035(m, tag), tag + ': NOT a member of A111035')
        ck.want(m % 24 == 15, tag + ': m mod 24 = %d, expected 15' % (m % 24))
        members.add(m)
    print('      -> %d distinct members, all re-verified' % len(members))
    return members


def check_gateway_vacancy(ck, members):
    """No bundled member admits an (even, odd) pair or a consecutive triple."""
    print('[5/5] gateway vacancy over all %d bundled members' % len(members))
    even_odd = []
    triples = []
    for m in sorted(members):
        tag = 'vacancy probe at %d' % m
        if m % 2 == 0 and ck.in_a111035(m + 1, tag):
            even_odd.append((m, m + 1))
        if (ck.in_a111035(m, tag) and ck.in_a111035(m + 1, tag)
                and ck.in_a111035(m + 2, tag)):
            triples.append(m)
    ck.want(not even_odd,
            'gateway vacancy broken: (even, odd) pairs %r' % (even_odd[:4],))
    ck.want(not triples, 'TRIPLE FOUND at n = %r' % (triples[:4],))
    print('      -> 0 (even, odd) pairs, 0 consecutive triples')


# --------------------------------------------------------------------------
def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    cat_dir = argv[1] if len(argv) > 1 else os.path.join(here, 'catalogs')
    print('A111035 catalogue verifier -- release v2.28')
    print('catalogue directory: %s' % os.path.relpath(cat_dir, here).replace(os.sep, '/'))
    print('')

    expected_rows = (
        ('class1_members_37.csv', 37),
        ('oddeven_pairs_322.csv', 322),
        ('square_pairs_719.csv', 719),
        ('class15_members_373.csv', 373),
    )
    tables = {}
    for name, count in expected_rows:
        path = os.path.join(cat_dir, name)
        if not os.path.exists(path):
            print('FAIL: missing catalogue %s' % name)
            return 1
        tables[name] = read_csv(path)
        if len(tables[name]) != count:
            print('FAIL: %s has %d rows, expected %d'
                  % (name, len(tables[name]), count))
            return 1

    ck = Checker()
    members = set()
    members |= check_class1(ck, tables['class1_members_37.csv'])
    members |= check_pairs(ck, tables['oddeven_pairs_322.csv'])
    members |= check_square_pairs(ck, tables['square_pairs_719.csv'])
    members |= check_class15(ck, tables['class15_members_373.csv'])
    check_gateway_vacancy(ck, members)

    print('')
    print('membership decisions made : %d' % ck.membership_calls)
    print('engine disagreements      : %d' % ck.engine_disagreements)
    print('failures                  : %d' % len(ck.failures))
    if ck.failures:
        for line in ck.failures[:40]:
            print('  FAIL %s' % line)
        print('VERDICT: FAIL')
        return 1
    print('VERDICT: PASS -- every bundled A111035 entry independently re-verified')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
