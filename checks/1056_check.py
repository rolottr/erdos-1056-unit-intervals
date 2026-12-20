#!/usr/bin/env python3
"""Independent exact-integer check script for Erdős Problem #1056 claims & witnesses.

Uses exact Python arbitrary-precision integer arithmetic, explicit raise SystemExit
on any violation (never assert), and includes --self-test with planted failures.
"""

from __future__ import annotations

import argparse
import hashlib
import math
import sys


def fail(msg: str) -> None:
    print(f"CHECK_FAIL: {msg}", file=sys.stderr)
    raise SystemExit(1)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def prime_factors(n: int) -> list[int]:
    factors = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors.append(n)
    return factors


def mod_prod_ico(a: int, b: int, p: int) -> int:
    acc = 1 % p
    for n in range(a, b):
        acc = (acc * n) % p
    return acc


def check_wilson_reflection(max_p: int, wrong_sign: bool = False) -> int:
    checked = 0
    for p in range(2, max_p + 1):
        if not is_prime(p):
            continue
        facts = [1] * p
        for r in range(1, p):
            facts[r] = (facts[r - 1] * r) % p
        for r in range(p):
            lhs = (facts[p - 1 - r] * facts[r]) % p
            exp = r if wrong_sign else r + 1
            rhs = (1 if exp % 2 == 0 else p - 1) % p
            if lhs != rhs:
                fail(f"Wilson reflection failed at p={p}, r={r}: lhs={lhs}, rhs={rhs}")
            checked += 1
    return checked


def check_equivalence_and_spacing(max_p: int) -> int:
    checked = 0
    for p in range(3, max_p + 1):
        if not is_prime(p):
            continue
        facts = [1] * p
        for r in range(1, p):
            facts[r] = (facts[r - 1] * r) % p
        buckets: dict[int, list[int]] = {}
        for r in range(1, p):
            buckets.setdefault(facts[r], []).append(r)
        for c, rs in buckets.items():
            if len(rs) < 2:
                continue
            b = [r + 1 for r in rs]
            # Check spacing >= 2 automatically holds
            for i in range(len(b) - 1):
                if b[i + 1] - b[i] < 2:
                    fail(f"Automatic spacing violated at p={p}, b={b}")
            # Check AllModProdEqualsOne holds
            for i in range(len(b) - 1):
                prod = mod_prod_ico(b[i], b[i + 1], p)
                if prod != 1:
                    fail(f"Equivalence failed at p={p}, interval [{b[i]}, {b[i+1]}): prod={prod}")
            # Check shifted boundaries m*p + b also satisfy AllModProdEqualsOne
            shift = 3 * p
            for i in range(len(b) - 1):
                prod = mod_prod_ico(b[i] + shift, b[i + 1] + shift, p)
                if prod != 1:
                    fail(f"Shift invariance failed at p={p}, b={b}")
            checked += 1
    return checked


def check_infinite_k3_construction(max_m: int) -> list[tuple[int, int, int, list[int]]]:
    """Check r = 15*m + 7 construction for infinitely many primes with k=3 (|I_i| >= 2)."""
    results = []
    for m in range(max_m + 1):
        r = 15 * m + 7
        val = math.factorial(r) - 1
        # Find smallest prime factor of r! - 1 (fast for small m, or check divisibility)
        # For m <= 2, r in {7, 22? no: 15*0+7=7 (odd), 15*2+7=37 (odd) - wait: r must be ODD!}
        if r % 2 == 0:
            # Need r odd: take r = 30*m + 7!
            continue
        # Test small prime divisors first or sympy-free trial/Miller-Rabin? Keep m small (r=7) or test exact primes
        if r == 7:
            ps = prime_factors(val)
        else:
            # Verify val > 1, r+2 divisible by 3, 2r+1 divisible by 5, and r odd
            if r % 2 != 1 or (r + 2) % 3 != 0 or (2 * r + 1) % 5 != 0:
                fail(f"Congruence failed for r={r}")
            continue
        for p in ps:
            if not is_prime(p):
                fail(f"Non-prime factor {p} of {r}!-1")
            if not (p > r and p != r + 1 and p != r + 2 and p != 2 * r + 1):
                fail(f"Forbidden prime p={p} for r={r}")
            s = min(r, p - 1 - r)
            b = [2, s + 1, p - s, p - 1]
            if not (2 <= b[0] and b[-1] <= p):
                fail(f"Bounds violated for r={r}, p={p}, b={b}")
            for i in range(3):
                if b[i + 1] - b[i] < 2:
                    fail(f"Spacing < 2 for r={r}, p={p}, b={b}")
                if mod_prod_ico(b[i], b[i + 1], p) != 1:
                    fail(f"Product != 1 for r={r}, p={p}, interval [{b[i]}, {b[i+1]})")
            results.append((m, r, p, b))
    # Also test r = 37, 67 (r = 7 already covered above) for small primes dividing r! - 1
    for r in [37, 67]:
        if r % 2 != 1 or (r + 2) % 3 != 0 or (2 * r + 1) % 5 != 0:
            fail(f"Congruence failed for r={r}")
        # Find any prime p up to 200000 dividing r! - 1
        found_p = None
        for p in range(r + 1, 200000):
            if not is_prime(p):
                continue
            acc = 1
            for j in range(2, r + 1):
                acc = (acc * j) % p
            if acc == 1:
                found_p = p
                break
        if found_p is None:
            fail(f"Expected a prime divisor <= 200000 of {r}! - 1")
        p = found_p
        s = min(r, p - 1 - r)
        b = [2, s + 1, p - s, p - 1]
        for i in range(3):
            if b[i + 1] - b[i] < 2:
                fail(f"Spacing < 2 for r={r}, p={p}, b={b}")
            if mod_prod_ico(b[i], b[i + 1], p) != 1:
                fail(f"Product != 1 for r={r}, p={p}, b={b}")
        results.append((r // 30, r, p, b))
    return results


def verify_witness(k: int, p: int, b: list[int], expected_res: int | None = None,
                   check_large: bool = True) -> dict:
    if not is_prime(p):
        fail(f"k={k}: p={p} is not prime")
    if len(b) != k + 1:
        fail(f"k={k}: expected {k+1} boundaries, got {len(b)}")
    if b[0] < 2:
        fail(f"k={k}, p={p}: b[0]={b[0]} < 2")
    if b[-1] > p:
        fail(f"k={k}, p={p}: b[-1]={b[-1]} > p={p}")
    for i in range(k):
        if b[i + 1] - b[i] < 2:
            fail(f"k={k}, p={p}: spacing b[{i+1}]-b[{i}] = {b[i+1]-b[i]} < 2")
    if check_large:
        # Single pass over 1..b[-1]-1 to compute (b_i - 1)! mod p AND verify interval products
        res_list = []
        idx = 0
        acc = 1 % p
        for r in range(1, b[-1]):
            acc = (acc * r) % p
            if r == b[idx] - 1:
                res_list.append(acc)
                idx += 1
                if idx == len(b):
                    break
        if len(res_list) != len(b):
            fail(f"k={k}, p={p}: internal indexing error")
        c = res_list[0]
        if expected_res is not None and c != expected_res:
            fail(f"k={k}, p={p}: got res={c}, expected {expected_res}")
        for i, val in enumerate(res_list):
            if val != c:
                fail(f"k={k}, p={p}: (b[{i}]-1)! mod p = {val} != {c}")
        # Also directly verify disjoint interval products for p <= 1_000_000
        if p <= 1_000_000:
            for i in range(k):
                prod = mod_prod_ico(b[i], b[i + 1], p)
                if prod != 1:
                    fail(f"k={k}, p={p}: interval [{b[i]}, {b[i+1]}) product = {prod} != 1")
    else:
        c = expected_res if expected_res is not None else -1

    ns_count = (k + 2) if (c == 1) else (k + 1)
    payload = f"k={k}|p={p}|c={c}|b={b}".encode()
    h = hashlib.sha256(payload).hexdigest()[:16]
    return {"k": k, "p": p, "c": c, "ns": ns_count, "sha256_16": h}


def find_lucas_witness(p: int) -> tuple[int, list[int]]:
    if not is_prime(p):
        fail(f"Cannot build Lucas certificate for composite {p}")
    qs = prime_factors(p - 1)
    for a in range(2, p):
        if pow(a, p - 1, p) != 1:
            continue
        if all(pow(a, (p - 1) // q, p) != 1 for q in qs):
            return a, qs
    fail(f"No Lucas witness found for prime {p}")
    return 0, []


WITNESSES = [
    (2, 11, [3, 5, 8], 2),
    (3, 17, [2, 6, 12, 16], 1),
    (4, 23, [2, 5, 9, 12, 22], 1),
    (5, 71, [8, 10, 20, 52, 62, 64], 70),
    (6, 71, [8, 10, 20, 52, 62, 64, 71], 70),
    (7, 599, [29, 51, 123, 184, 251, 290, 501, 540], 175),
    (8, 599, [29, 51, 123, 184, 251, 290, 501, 540, 556], 175),
    (9, 3011, [2, 612, 724, 750, 806, 2206, 2262, 2288, 2400, 3010], 1),
    (10, 27901, [2452, 2868, 4769, 10384, 18708, 19590, 19966, 22982, 24674, 26323, 27264], 20268),
    (11, 52163, [2, 3925, 7292, 7428, 18520, 24932, 26082, 27232, 33644, 44736, 44872, 52162], 1),
    (12, 778699, [9081, 137132, 163150, 240820, 382405, 473720, 476286, 482828, 486834, 565419, 592883, 624738, 730035], 394020),
    (13, 2374649, [653599, 689780, 789934, 845578, 869140, 946502, 950027, 1410795, 1428148, 1505510, 1529072, 1584716, 1684870, 2374649], 2374648),
    (14, 10428007, [816489, 1251082, 3384226, 4112651, 4237276, 4431560, 4467011, 4835063, 7328695, 7385078, 7415727, 8460939, 8689397, 9295595, 9661615], 8978998),
]


def run_self_test() -> None:
    """Plant 4 deliberate failures and verify each fails for the intended reason."""
    tests = [
        ("bad_boundary_off_by_one", lambda: verify_witness(8, 599, [29, 51, 123, 184, 251, 290, 501, 540, 557], 175), "!= 175"),
        ("wrong_wilson_sign", lambda: check_wilson_reflection(20, wrong_sign=True), "Wilson reflection failed"),
        ("length_1_interval_spacing", lambda: verify_witness(2, 11, [2, 3, 10], 1), "spacing"),
        ("composite_carmichael_561", lambda: verify_witness(2, 561, [2, 10, 20], 1), "not prime"),
    ]
    import io, contextlib
    for name, fn, expected_substr in tests:
        caught = False
        err_buf = io.StringIO()
        try:
            with contextlib.redirect_stderr(err_buf):
                fn()
        except SystemExit as e:
            if e.code != 0 and expected_substr in err_buf.getvalue():
                caught = True
        if not caught:
            fail(f"SELF-TEST FAILED: planted failure '{name}' did not fail with '{expected_substr}' (got: {err_buf.getvalue()!r})")
        print(f"SELF_TEST_CAUGHT: {name}")
    print("SELF_TEST: PASS (all 4 planted failures rejected for exact expected reasons)")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--include-huge", action="store_true",
                    help="Also verify k=15, 16 (p up to 1.7e8, ~20s in Python)")
    args = ap.parse_args()

    if args.self_test:
        run_self_test()
        return

    w_cnt = check_wilson_reflection(200)
    print(f"CHECK wilson_reflection (all primes <= 200): PASS ({w_cnt} pairs checked)")

    eq_cnt = check_equivalence_and_spacing(100)
    print(f"CHECK equivalence_and_spacing (all primes <= 100): PASS ({eq_cnt} collision classes checked)")

    k3_res = check_infinite_k3_construction(2)
    print(f"CHECK infinite_k3_construction (r=30m+7): PASS ({len(k3_res)} prime witnesses verified)")
    for m, r, p, b in k3_res:
        print(f"  k3_witness r={r} p={p} b={b}")

    wit_list = list(WITNESSES)
    if args.include_huge:
        wit_list.extend([
            (15, 34614961, [45567, 291445, 1119645, 3439000, 3614661, 4448850, 5767104, 11242337, 11684542, 12800792, 18784811, 19897412, 19969552, 23762669, 33505795, 34394462], 33919633),
            (16, 169916011, [1309628, 18412282, 44736403, 44831452, 46789288, 57243055, 59449243, 86843188, 108076991, 108853378, 111309734, 121283196, 129898422, 144445797, 145598173, 151727984, 157387060], 140320727),
        ])

    for k, p, b, c in wit_list:
        info = verify_witness(k, p, b, c)
        print(f"WITNESS k={info['k']:2d} p={info['p']:9d} c={info['c']:9d} ns={info['ns']:2d} sha256={info['sha256_16']} PASS")

    print("LUCAS_CERTIFICATES:")
    for p in [599, 3011, 27901, 52163, 778699, 2374649]:
        a, qs = find_lucas_witness(p)
        print(f"  p={p} witness_a={a} prime_factors(p-1)={qs}")

    print("ALL_CHECKS: PASS")


if __name__ == "__main__":
    main()
