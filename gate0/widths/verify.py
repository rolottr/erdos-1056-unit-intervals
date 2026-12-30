"""Exact small-width tests for Erdos 1056. Coefficients in ascending order."""
import hashlib
import itertools
import json
import math
import sys
from functools import lru_cache, reduce
from pathlib import Path


def check(ok, detail):
    if not ok:
        print("VIOLATION:", detail)
        raise SystemExit(10)


def block(start, width):
    f = [1]
    for j in range(start + 1, start + width + 1):
        f = [a + j*b for a, b in zip([0]+f, f+[0])]
    f[0] -= 1
    return tuple(f)


def polynomials(widths):
    return tuple(block(s, d) for s, d in zip(itertools.accumulate(widths, initial=0), widths))


def remainder(f, g, p=None):
    v = list(f)
    if p:
        v = [x % p for x in v]
    while v:
        if v[-1] == 0:
            v.pop()
        elif len(v) < len(g):
            break
        else:
            c = v[-1] * pow(g[-1], -1, p) % p if p else v[-1]
            for i, a in enumerate(g, -len(g)):
                t = v[i] - a*c
                v[i] = t % p if p else t
    return v


@lru_cache(None)
def lattice(fs):
    """Integer row elimination from the highest power down to the constant."""
    h, *others = sorted(fs, key=len)
    d = len(h)-1
    rows = []
    for f in others:
        v = remainder(f, h)
        for _ in range(d):
            rows.append(v + [0]*(d-len(v)))
            v = remainder([0]+v, h)
    index = 1
    linear = h[:2]
    for j in reversed(range(d)):
        a = rows.pop()
        for i, b in enumerate(rows):
            while b[j]:
                q = a[j] // b[j]
                a, b = b, [x-q*y for x, y in zip(a, b)]
            rows[i] = b
        pivot = abs(a[j])
        check(pivot > 0, ("rank", fs, j))
        if j == 1:
            linear = a[:2]
        index *= pivot
    c, ell = linear
    check(pivot % ell == 0 and c % ell == 0, ("linear", fs))
    modulus = pivot // abs(ell)
    m = (-c // ell) % modulus
    for f in fs:
        check(sum(a*pow(m, j, modulus) for j, a in enumerate(f)) % modulus == 0,
              ("extraction", fs, modulus, m))
    return pivot, index, modulus, m


@lru_cache(None)
def factors(n):
    primes = []
    q = 2
    while q*q <= n:
        if n % q == 0:
            primes.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        primes.append(n)
    return primes


def common(f, g, p):
    while g:
        f, g = g, remainder(f, g, p)
    return f


@lru_cache(None)
def resultant(f, g):
    """Direct Sylvester determinant by fraction-free elimination."""
    m, n = len(f)-1, len(g)-1
    a = [[0]*i + list(h) + [0]*(r-1-i)
         for h, r in ((f, n), (g, m)) for i in range(r)]
    last = 1
    for j in range(m+n-1):
        pivot = next(i for i in range(j, m+n) if a[i][j])
        a[j], a[pivot] = a[pivot], a[j]
        for i in range(j+1, m+n):
            for t in range(j+1, m+n):
                num = a[j][j]*a[i][t] - a[i][j]*a[j][t]
                check(num % last == 0, ("division", f, g))
                a[i][t] = num // last
        last = a[j][j]
    return abs(a[-1][-1])


def mulmod(a, b, h, p):
    v = [0]*(len(a)+len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return remainder(v, h, p)


def degrees(fs, p):
    h = reduce(lambda f, g: common(f, g, p), fs)
    u, v, n = [1], [0, 1], p
    while n:
        if n % 2:
            u = mulmod(u, v, h, p)
        v = mulmod(v, v, h, p)
        n //= 2
    u += [0, 0]
    u[1] -= 1
    return len(h)-1, len(common(h, remainder(u, h, p), p))-1


def analyze(widths):
    fs = polynomials(widths)
    n, size, modulus, m = lattice(fs)
    pair = math.gcd(*(resultant(f, g) for f, g in itertools.combinations(fs, 2)))
    if len(fs) == 2:
        check(pair == size, ("Sylvester", widths))
    check(pair % size == 0 and size % n == 0, ("index", widths))
    data = {}
    for p in factors(pair):
        d, roots = degrees(fs, p)
        check((n % p == 0) == (d > 0), ("support", widths, p))
        check(size % (p**d) == 0, ("rank", widths, p))
        check(roots == 0 or p > sum(widths), ("span", widths, p))
        check((size // n % p == 0) == (d >= 2), ("cyclic", widths, p))
        if modulus % p == 0:
            check(roots > 0 and m % p + sum(widths) < p, ("linear root", widths, p))
        if d == 1:
            check(modulus % p == 0, ("simple gcd", widths, p))
        if p <= 101:
            direct = sum(all(math.prod(range(m+s+1, m+s+w+1)) % p == 1
                             for s, w in zip(itertools.accumulate(widths, initial=0), widths))
                         for m in range(p))
            check(roots == direct, ("direct", widths, p))
        data[p] = (d, roots)
    return n, size, pair, data, modulus, m


def witness(p, boundaries):
    check(factors(p) == [p], ("prime", p))
    shift = p*((boundaries[0]-1)//p)
    q = [b-shift-1 for b in boundaries]
    check(0 <= q[0] and q[-1] < p, ("normalize", p, q))
    for a, b in zip(boundaries, boundaries[1:]):
        check(a < b and math.prod(range(a, b)) % p == 1, ("interval", p, a, b))
    check(len({math.factorial(x) % p for x in q}) == 1, ("factorials", p, q))
    widths = tuple(b-a for a, b in zip(q, q[1:]))
    if widths[0] == 1:
        n = math.gcd(*(math.prod(range(a+1, b+1))-1 for a, b in zip(q, q[1:])))
        check(q[0] == 0 and n % p == 0, ("singleton", q, p))
    else:
        check(lattice(polynomials(widths))[0] % p == 0, ("contraction", widths, p))


def calibrate(planted):
    witness(11, [3, 5, 7 if planted else 8])
    witness(5, [6, 7, 9])
    witness(17, [1, 2, 6, 12, 16])
    witness(23, [2, 5, 9, 12, 22])
    witness(71, [8, 10, 20, 52, 62, 64, 71])
    for q, p in ((7, 5039), (25, 907), (31, 787), (37, 439)):
        indices = {0, 1, q, p-1-q, p-2}
        check(p % 4 == 3 and len(indices) == 5, ("tetrad", q, p))
        witness(p, [x+1 for x in sorted(indices)])
    check(analyze((2, 2))[:4] == (2, 4, 4, {2: (2, 0)}), "quadratic control")
    check(analyze((7, 3, 4))[:4] == (1, 1, 23, {23: (0, 0)}), "pairwise trap")
    check(analyze((3, 5))[3][17] == (2, 0), "large extension prime")
    pair = analyze((4, 4))
    check(pair[3][23] == (2, 2) and pair[4] % 23 != 0, "two rational roots")
    for widths, p, a in [((4, 6, 4), 17, 1), ((3, 4, 3, 10), 23, 1),
                         ((2, 10, 32, 10, 2, 7), 71, 7)]:
        check(lattice(polynomials(widths))[2:] == (p, a), ("extracted", widths))


def scan():
    constants = {}
    for k in range(2, 6):
        counts = [0]*6
        for widths in itertools.product(range(1, 5), repeat=k):
            n, size, pair, data, modulus, _ = analyze(widths)
            flags = [True, pair > 1, n > 1, any(p > sum(widths) and d for p, (d, r) in data.items()),
                     any(r for d, r in data.values()), modulus > 1]
            counts = [a+int(b) for a, b in zip(counts, flags)]
        constants["row"+str(k)] = " | ".join(map(str, counts))
    for p in range(3, 102, 2):
        if factors(p) == [p]:
            for x in range(p):
                c = math.factorial(x) % p
                r = math.factorial(p-1-x) % p
                check(c*r % p == (-1)**(x+1) % p, ("reflection", p, x))
    return constants


def main():
    if "--self-test" in sys.argv:
        calibrate("--control" not in sys.argv)
        print("CONTROL_OK")
        return
    calibrate(False)
    constants = scan()
    print(json.dumps(constants, sort_keys=True))
    if "--emit" in sys.argv:
        path = Path(__file__)
        manifest = {"script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                    "constants": constants}
        path.with_name("constants.json").write_text(json.dumps(manifest, indent=2)+"\n")


if __name__ == "__main__":
    main()
