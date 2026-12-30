#!/usr/bin/env python3
"""Independent exact replay for the complementary-image tests and Lee's 16 blocks."""
import argparse
import hashlib
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, prod
from pathlib import Path
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEE = (1309627, 18412281, 44736402, 44831451, 46789287, 57243054, 59449242,
       86843187, 108076990, 108853377, 111309733, 121283195, 129898421,
       144445796, 145598172, 151727983, 157387059)


def verify(ok, msg):
    if not ok:
        print("VIOLATION:", msg, file=sys.stderr)
        raise SystemExit(10)


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def invlist(seq, p):
    acc = [1]
    for v in seq:
        acc.append(acc[-1] * v % p)
    inverse = pow(acc.pop(), -1, p)
    for i in range(len(seq) - 1, -1, -1):
        acc[i] = acc[i] * inverse % p
        inverse = inverse * seq[i] % p
    return acc


def translate(vals, start, count, p):
    """Lagrange evaluation on a disjoint translate of the integer grid."""
    d = len(vals) - 1
    den = [(start + i) % p for i in range(-d, count)]
    verify(0 not in den, "interpolation pole")
    inv = invlist(den, p)
    fac = [1]
    for i in range(1, d + 1):
        fac.append(fac[-1] * i % p)
    z = invlist(fac, p)
    weights = [x * z[i] * z[d-i] * (-1 if (d-i) % 2 else 1) % p
               for i, x in enumerate(vals)]
    width = ((len(vals) * (p-1)**2).bit_length() + 7) // 8

    def pack(lst):
        return int.from_bytes(b''.join(v.to_bytes(width, 'little') for v in lst), 'little')

    raw = (pack(weights) * pack(inv)).to_bytes(width * (len(weights) + len(inv)), 'little')
    scale = 1
    for v in den[:d+1]:
        scale = scale * v % p
    out = []
    for i in range(count):
        j = width * (d + i)
        out.append(int.from_bytes(raw[j:j+width], 'little') * scale % p)
        if i + 1 < count:
            scale = scale * inv[i] * den[d+i+1] % p
    return out


def fast_factorials(p, indices, block):
    targets = [min(n, p-1-n) for n in indices]
    length = max(targets) // block
    vals = [1, block + 1]
    d = 1
    while d < block:
        other = translate(vals, d * pow(block, -1, p) % p, 2*d+1, p)
        vals += translate(vals, d+1, d, p)
        vals = [x * y % p for x, y in zip(vals, other)]
        d *= 2
    verify(d == block, "doubling schedule")
    table = vals[:]
    while len(table) < length:
        table.extend(translate(vals, len(table), min(block*2, length-len(table)), p))
    acc = [1]
    for v in table:
        acc.append(acc[-1] * v % p)
    res = []
    for n, m in zip(indices, targets):
        x = acc[m // block]
        for j in range(m // block * block + 1, m + 1):
            x = x * j % p
        res.append(x if n == m else pow(x, -1, p) * (1 if n % 2 else -1) % p)
    return res


def witness(p, indices, residue, block):
    verify(prime(p), "composite witness")
    verify(0 <= indices[0] and indices[-1] < p and
           all(x < y for x, y in zip(indices, indices[1:])), "boundary order")
    vals = fast_factorials(p, indices, block)
    verify(residue != 0 and all(x == residue for x in vals), "factorial mismatch")
    return vals


def packing(p, groups):
    peaks = [0, 0]
    for y, row in groups.items():
        if len(row) <= min(peaks):
            continue
        key = pow(y, 4, p) != 1
        if len(row) > peaks[key]:
            peaks[key] = len(row)
    for generic, m in enumerate(peaks):
        bound = 0
        diff = 0
        for h in range(1, min(p, 64) + 1):
            bound += m + 2*diff
            verify((m*h)**2 <= (p+h-1)*bound, "packing cap")
            diff += h//2 if generic and h%2 == 0 else h


def grid(hist):
    k = max(hist)
    q = sum(hist.values())
    verify(q == sum(i*c for i, c in hist.items()), "grid mean")
    den = 8*k

    def val(j):
        return sum(c * j**i * den**(k-i) for i, c in hist.items())

    center = val(4*k)**2
    verify(4*center >= q*q*den**(2*k), "midpoint")
    gap = max(abs(val(j)*val(den-j)-center) for j in range(2*k, 4*k+1))
    verify(gap * (16*k*(k+1))**(2*k) >= center * factorial(2*k), "grid oscillation")


def histograms(n, limit):
    if n == 0:
        yield ()
    for first in range(1, min(n, limit) + 1):
        for rest in histograms(n-first, first):
            yield (first,) + rest


def census(p):
    vals = [1] * p
    for n in range(1, (p+1)//2):
        vals[n] = vals[n-1] * n % p
    reflected = invlist(vals[:p//2], p)
    for n in range((p+1)//2, p):
        vals[n] = reflected[p-1-n] if n%2 else p-reflected[p-1-n]
    groups = {}
    for i, y in enumerate(vals):
        groups.setdefault(y, []).append(i)
    packing(p, groups)
    r = min(groups, key=lambda x: (-len(groups[x]), x))
    loc = groups[r]
    acc = 1
    for i in range(1, p):
        acc = acc * i % p
        verify(acc == vals[i], "reflection")
    for x, y in zip(loc, loc[1:]):
        z = 1
        for n in range(x+1, y+1):
            z = z*n % p
        verify(z == 1, "unit interval")
    groups[1] = groups[1][1:]
    hist = Counter(map(len, groups.values()))
    hist[0] += p-1-len(groups)
    grid(hist)
    return ('F', p, max(hist), len(loc), r, *loc), list(groups.values()), hist


def pair_check(p, j, miss, peak, total):
    base = (p-1)**2 * (p-j) + miss*j*(j-1)
    verify(total >= base and (total > base) == (peak >= 3), "pair excess")
    return total - base


def smooth(p, labels, groups, hist):
    q = p-1
    k = max(hist)
    for j in range(p+1):
        for stop in {isqrt(p), q}:
            b = (p+stop-1)//stop
            w = [sum((x-i) % p >= j for i in range(b)) for x in range(p)]
            target = sum(c * Fraction(p-j, p)**i for i, c in hist.items()) / q
            values = []
            for label in labels[:stop*p]:
                z = sum(prod(w[label[n]] for n in row) * b**(k-len(row)) for row in groups)
                u = sum(all(label[n] >= j for n in row) for row in groups)
                verify(abs(z-u*b**k) <= (b-1)*b**k, "box error")
                values.append(z + hist[0]*b**k)
            den = q*b**k*target.denominator
            ref = q*b**k*target.numerator
            second = Fraction(sum((x*target.denominator-ref)**2 for x in values),
                              len(values) * den**2)
            bound = 1 + 8*k*(3 + stop.bit_length())**(2*k)
            verify(second * stop <= bound, "box second moment")


def cuts(p, groups, hist, inv, rows, excess):
    q = p-1
    pairs = set()
    sums = [[0, 0, 0] for j in range(p+1)]
    labels = []
    singles = [row[0] for row in groups if len(row) == 1]
    others = [row for row in groups if len(row) > 1]
    for a in range(1, p):
        table = [x*a % p for x in inv]
        for s in range(p):
            label = table[s:] + table[:s]
            pairs.add(tuple(label[:2]))
            if p <= 7:
                labels.append(label)
            low = [0]*p
            high = [0]*p
            for n in singles:
                low[label[n]] = high[label[n]] = 1
            for row in others:
                x = y = label[row[0]]
                for n in row[1:]:
                    v = label[n]
                    if v < x:
                        x = v
                    if v > y:
                        y = v
                low[x] = high[y] = 1
            u, v = q, hist[0]
            for j, cols in enumerate(sums):
                cols[0] += u
                cols[1] += v
                cols[2] += u*v
                if j < p:
                    u -= low[j]
                    v += high[j]
        if a in (isqrt(p), q):
            for j, cols in enumerate(sums):
                rows.append(('C', p, a, j, *cols))
                if a == q and 2 <= j < p:
                    diff = pair_check(p, j, hist[0], max(hist), cols[0])
                    if j == p//2:
                        excess[p] = diff
    verify(len(pairs) == p*q and all(x != y for x, y in pairs), "ordered outputs")
    if p <= 7:
        smooth(p, labels, groups, hist)


def zero_rows(p, inv):
    for r in range(1, min(3, p)+1):
        tested = peak = 0
        for ns in combinations(range(p), r):
            if r == 1:
                tested += 1
                peak = max(peak, inv.count(0))
                continue
            for tail in product(range(1, p), repeat=r-2):
                counts = [0]*p
                for s in range(p):
                    v = inv[(s+ns[0]) % p]
                    if tail:
                        v += tail[0] * inv[(s+ns[1]) % p]
                    last = (s+ns[-1]) % p
                    if last:
                        counts[-v*last % p] += 1
                    elif v % p == 0:
                        for h in range(1, p):
                            counts[h] += 1
                peak = max(peak, max(counts[1:]))
                tested += p-1
        verify(tested == comb(p, r)*(p-1)**(r-1) and peak <= 2*r-1, "Fourier zeros")
        yield ('Z', p, r, tested, peak)


def sparse_rows():
    for n in range(4, 129):
        window = [p for p in range(2*n+1, 2*n+isqrt(n)+1) if prime(p)]
        modulus = prod(window)
        factors = [(factorial(i)-1) % modulus for i in range(2, n+1)]
        h = gcd(modulus, prod(factors))
        if h == 1:
            continue
        primes = [p for p in window if h % p == 0]
        for ell in (2, 3, 5, 7):
            blocks = [prod(v for i, v in enumerate(factors, 2) if i % ell == a) % h
                      for a in range(ell)]
            sizes = [sum(x % p == 0 for x in blocks) for p in primes]
            sums = []
            for j in range(ell+1):
                total = 0
                for batch in combinations(blocks, j):
                    g = gcd(h, prod(batch))
                    total += sum(g % p == 0 for p in primes)
                verify(total == sum(comb(ell, j)-comb(ell-r, j) for r in sizes),
                       "support polynomial")
                sums.append(total)
            yield ('S', n, ell, len(primes), *sums)


def sparse_grid():
    trials = 0
    for k in range(1, 7):
        d = 16*k
        for r in range(1, k+1):
            for sizes in ((r,), (1, r), (r, k, k)):
                def ratio(j):
                    den = len(sizes) * comb(d, j)
                    a = den - sum(comb(d-x, j) for x in sizes)
                    b = den - sum(comb(d-x, d-j) for x in sizes)
                    return Fraction((a+b-den)*den, a*b)
                c = ratio(d//2)
                if c:
                    delta = max(abs(ratio(j)-c) for j in range(d//4, d//2+1))
                    verify(delta * 16**k * (32*k*(k+1))**(2*k) >=
                           factorial(2*k)*c**(2*k-1), "sparse oscillation")
                    trials += 1
    return trials


def replay():
    rows, excess, fib = [], {}, {}
    for p in [n for n in range(2, 258) if prime(n)] + [599, 3011, 52163]:
        record, groups, hist = census(p)
        rows.append(record)
        fib[p] = record
        if p <= 47:
            inv = [0] + [pow(x, -1, p) for x in range(1, p)]
            cuts(p, groups, hist, inv, rows, excess)
            if p <= 11:
                rows.extend(zero_rows(p, inv))
    for p, expected in ((5, 3), (11, 3), (17, 5), (23, 6), (71, 7)):
        verify(fib[p][3] == expected, "reference maximum")
    hist_count = 0
    for q in range(1, 13):
        for parts in histograms(q, q):
            hist = Counter(parts)
            hist[0] += q-len(parts)
            grid(hist)
            hist_count += 1
    sparse = list(sparse_rows())
    rows.extend(sparse)
    n_sparse = sparse_grid()
    small = tuple(range(257))
    vals = fast_factorials(257, small, 8)
    verify(vals == [factorial(i) % 257 for i in small], "interpolation controls")
    p = 169916011
    vals = witness(p, LEE, 140320727, 4096)
    rows.append(('W', p, vals[0], *LEE))
    data = ''.join(' '.join(map(str, row)) + '\n' for row in rows).encode()
    verify(data == (HERE / 'witness.txt').read_bytes(), "C++ mismatch")
    counts = Counter(row[0] for row in rows)
    constants = {
        "lines": len(rows), "prime_cases": counts["F"], "cuts": counts["C"],
        "profiles": hist_count, "sparse_cases": counts["S"]//4, "sparse_grid": n_sparse,
        "zero_cases": sum(row[3] for row in rows if row[0] == "Z"),
        "excess11": excess[11], "excess17": excess[17],
        "fc52163": str(list(fib[52163][5:])),
        "lee_prime": p, "lee_residue": vals[0], "lee_count": len(vals)-1,
        "lee_indices": str(list(LEE)),
        "witness_sha256": hashlib.sha256(data).hexdigest(),
        "cpp_sha256": digest(HERE / "probe.cpp"),
    }
    return data, constants


def calibration(fault):
    witness(257, (1, 2 if fault == "endpoint" else 255), 1, 8)
    record, groups, hist = census(11)
    rows, excess = [], {}
    inv = [0] + [pow(n, -1, 11) for n in range(1, 11)]
    cuts(11, groups, hist, inv, rows, excess)
    value = next(row[4] for row in rows if row[:4] == ('C', 11, 10, 5))
    pair_check(11, 5, hist[0], 2 if fault == "cap" else record[2], value)
    if fault == "order":
        witness(257, (1, 1, 255), 1, 8)
    print("CONTROL_OK")


def self_test():
    for fault, reason in (("cap", "pair excess"), ("endpoint", "factorial mismatch"),
                          ("order", "boundary order"), ("control", "")):
        run = subprocess.run([sys.executable, __file__, "--case", fault],
                             capture_output=True, text=True, timeout=3)
        if reason:
            verify(run.returncode == 10 and run.stderr.strip() == "VIOLATION: " + reason,
                   "fault not detected " + fault)
            print(fault, "exit=10", run.stderr.strip())
        else:
            verify(run.returncode == 0 and run.stdout.strip() == "CONTROL_OK", "control")
    calibration("control")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--write-constants", action="store_true")
    parser.add_argument("--emit", action="store_true")
    parser.add_argument("--case", choices=["cap", "endpoint", "order", "control"])
    args = parser.parse_args()
    if args.case:
        return calibration(args.case)
    if args.self_test:
        return self_test()
    data, constants = replay()
    if args.write_constants:
        manifest = {"script": Path(__file__).name, "script_sha256": digest(Path(__file__)),
                    "constants": constants}
        (HERE / "constants.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    if args.emit:
        sys.stdout.buffer.write(data)
    else:
        for name, value in sorted(constants.items()):
            print(name, value)
        for p in (11, 17):
            diff = constants["excess" + str(p)]
            print("mean excess", p, Fraction(diff, p*(p-1)), "%.8f" % (diff / (p*(p-1))))
        print("PASS exact finite replay")


if __name__ == "__main__":
    main()
