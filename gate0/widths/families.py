"""Recompute the larger width families with exact integer elimination."""
from itertools import product
from math import gcd
from .verify import check, degrees, factors, polynomials
from centered import exact_ideal_cap_Z


def batch(name, tuples, expected):
    total = clean = rational = 0
    for widths in tuples:
        fs = polynomials(widths)
        n = exact_ideal_cap_Z(widths)
        check(n > 0, ("rank", widths))
        # A prime dividing all widths forces a zero factor in every
        # interval, so it cannot produce a prime-field solution.
        while (shared := gcd(n, *widths)) > 1:
            n //= shared
        total += 1
        if n == 1:
            clean += 1
        else:
            check(n.bit_length() <= 48, ("trial division bound", widths, n))
            rational += any(degrees(fs, p)[1] > 0 for p in factors(n))
    got = total, clean, rational
    check(got == expected, (name, got, expected))
    print(name, got)


def progressions():
    for k in range(3, 8):
        for start in range(1, 4):
            yield tuple(range(start, start+k))
        yield tuple(range(2, 2*k+1, 2))
        yield tuple(range(k+1, 1, -1))


def main():
    batch("triples", product(range(2, 13), repeat=3), (1331, 1301, 14))
    batch("quadruples", product(range(2, 9), repeat=4), (2401, 2401, 0))
    batch("quintuples", product(range(2, 6), repeat=5), (1024, 1024, 0))
    for k, last in [(3, 18), (4, 14)]:
        batch(f"constant {k}", ((d,)*k for d in range(2, last+1)), (last-1, last-1, 0))
    for k, expected in [(3, (144, 123, 3)), (4, (144, 143, 0)),
                        (5, (125, 123, 0)), (6, (125, 125, 0))]:
        half = product(range(2, 25 if k <= 4 else 11, 2), repeat=(k+1)//2)
        batch(f"palindromes {k}", (t + t[:k//2][::-1] for t in half), expected)
    for w in [(2, 10, 2, 10, 2), (10, 2, 10, 2, 10)]:
        check(degrees(polynomials(w), 3) == (2, 0), ("extension only", w))
    batch("progressions", progressions(), (25, 25, 0))


if __name__ == "__main__":
    main()
