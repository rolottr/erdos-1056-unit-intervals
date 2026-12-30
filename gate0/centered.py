"""Direct product, integer ideal and centered factorial checks for Erdős #1056."""
import argparse
from itertools import combinations
import math
import os
import subprocess
import sys

VIOLATION_EXIT_CODE = 10


def is_prime_exact(n):
    if not isinstance(n, int) or n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    f = 5
    while f * f <= n:
        if n % f == 0 or n % (f + 2) == 0:
            return False
        f += 6
    return True


def verify_all_mod_prod_one(p, boundaries, require_len_ge_2=False):
    """Exact verification of FormalConjectures `AllModProdEqualsOne p boundaries`
    with `p.Prime` and `StrictMono boundaries`.
    Returns (ok: bool, reason: str).
    """
    if not is_prime_exact(p):
        return False, f"modulus p={p} is not prime"
    if len(boundaries) < 3:
        return False, f"need k >= 2 intervals (at least 3 boundaries), got {len(boundaries)}"
    for i in range(len(boundaries) - 1):
        b0, b1 = boundaries[i], boundaries[i + 1]
        if b0 < 0 or b1 <= b0:
            return False, f"boundaries not strictly increasing at index {i}: {b0} >= {b1}"
        if require_len_ge_2 and (b1 - b0) < 2:
            return False, f"interval {i} [{b0}, {b1}) has length {b1 - b0} < 2"
        prod = 1
        for n in range(b0, b1):
            r = n % p
            if r == 0:
                return False, f"interval {i} [{b0}, {b1}) contains multiple of p: n={n} == 0 (mod {p})"
            prod = (prod * r) % p
        if prod != 1:
            return False, f"interval {i} [{b0}, {b1}) has product {prod} != 1 (mod {p})"
    return True, "ok"


def verify_noll_simmons(p, qs):
    """Exact verification of `erdos_1056.variants.noll_simmons`:
    p prime, strictly increasing Q_i < p, all Q_i! congruent mod p."""
    if not is_prime_exact(p):
        return False, f"p={p} not prime"
    if len(qs) < 2:
        return False, "need at least 2 Q values"
    for i in range(len(qs)):
        if qs[i] < 0 or qs[i] >= p:
            return False, f"Q[{i}]={qs[i]} out of range [0, {p})"
        if i > 0 and qs[i] <= qs[i - 1]:
            return False, f"Q not strictly increasing at {i}"
    target = None
    for q in qs:
        f = 1
        for x in range(2, q + 1):
            f = (f * x) % p
        if target is None:
            target = f
        elif f != target:
            return False, f"{q}! == {f} != {target} (mod {p})"
    return True, f"common_residue={target}"


def poly_mul_z(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] += ai * bj
    return res


def build_interval_polys(lengths):
    polys = []
    offset = 0
    for d in lengths:
        p = [1]
        for j in range(offset, offset + d):
            p = poly_mul_z(p, [j, 1])
        p[0] -= 1
        polys.append(p)
        offset += d
    return polys


def poly_rem_monic_z(a, m):
    dm = len(m) - 1
    r = list(a)
    while len(r) - 1 >= dm:
        lead = r[-1]
        if lead != 0:
            shift = len(r) - 1 - dm
            for i in range(dm):
                r[shift + i] -= lead * m[i]
        r.pop()
    if len(r) < dm:
        r.extend([0] * (dm - len(r)))
    return r


def xgcd_exact(a, b):
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def exact_ideal_cap_Z(lengths):
    """Exact non-negative generator G of (P_1(X)-1, ..., P_k(X)-1) ∩ Z in Z[X]."""
    polys = build_interval_polys(lengths)
    piv_idx = min(range(len(polys)), key=lambda i: len(polys[i]))
    f0 = polys[piv_idx]
    d = len(f0) - 1
    rows = []
    for idx, fi in enumerate(polys):
        if idx == piv_idx:
            continue
        rem = poly_rem_monic_z(fi, f0)
        for _ in range(d):
            if any(rem):
                rows.append(list(reversed(rem)))
            rem = poly_rem_monic_z([0] + rem, f0)
    pivots = [None] * d
    for v in rows:
        for c in range(d):
            vc = v[c]
            if vc == 0:
                continue
            pc = pivots[c]
            if pc is None:
                if vc < 0:
                    v = [-x for x in v]
                for c2 in range(c + 1, d):
                    p2 = pivots[c2]
                    if p2 is not None and v[c2] != 0:
                        q = v[c2] // p2[c2]
                        if q:
                            for j in range(c2, d):
                                v[j] -= q * p2[j]
                pivots[c] = v
                break
            g, s, t = xgcd_exact(pc[c], vc)
            a, b = pc[c] // g, vc // g
            new_p = [0] * d
            new_v = [0] * d
            for j in range(c, d):
                new_p[j] = s * pc[j] + t * v[j]
                new_v[j] = -b * pc[j] + a * v[j]
            for c2 in range(c + 1, d):
                p2 = pivots[c2]
                if p2 is not None and new_p[c2] != 0:
                    q = new_p[c2] // p2[c2]
                    if q:
                        for j in range(c2, d):
                            new_p[j] -= q * p2[j]
            pivots[c] = new_p
            v = new_v
    if pivots[d - 1] is None:
        return 0
    return abs(pivots[d - 1][d - 1])


def verify_wilson_involution_small():
    """Verify (p-1-x)! * (-1)^x * x! == -1 (mod p) for all primes 5 <= p <= 100 and all 0 <= x < p."""
    primes_checked = 0
    for p in range(5, 101):
        if not is_prime_exact(p):
            continue
        facts = [1] * p
        for x in range(1, p):
            facts[x] = (facts[x - 1] * x) % p
        for x in range(p):
            sign = 1 if (x % 2 == 0) else (p - 1)
            lhs = (facts[p - 1 - x] * sign * facts[x]) % p
            if lhs != p - 1:
                return False, f"Wilson involution failed at p={p}, x={x}: lhs={lhs}"
        primes_checked += 1
    return True, f"checked {primes_checked} primes"


def verify_At_centered_theorem():
    """Verify A_t = (2t-1)!! - 2^t theorem on all 5 pairwise-GCD primes for even t <= 300."""
    known_pairs = [
        (311, 126, 154),
        (331, 66, 164),
        (359, 50, 178),
        (439, 182, 218),
        (971, 20, 124),
    ]
    values = {t: math.prod(range(1, 2*t, 2)) - 2**t for t in range(2, 301, 2)}
    hits = sorted((g, a, b) for a, b in combinations(values, 2)
                  if (g := math.gcd(values[a], values[b])) > 1)
    if hits != known_pairs:
        return False, f"unexpected centered pair gcds: {hits}"
    for p, t1, t2 in known_pairs:
        if not is_prime_exact(p) or p <= 2 * t2:
            return False, f"invalid prime/bound for A_t hit: p={p}, t2={t2}"
        for t in (t1, t2):
            dbl = 1
            for j in range(1, t + 1):
                dbl = (dbl * (2 * j - 1)) % p
            if dbl != pow(2, t, p):
                return False, f"p={p} does not divide A_{t}"
        M = (p - 1) // 2
        boundaries = [M - t2 + 1, M - t1 + 1, M + 1, M + t1 + 1, M + t2 + 1]
        ok, msg = verify_all_mod_prod_one(p, boundaries, require_len_ge_2=True)
        if not ok:
            return False, f"A_t boundaries failed at p={p}: {msg}"
    return True, f"verified {len(known_pairs)} centered k=4 A_t witnesses"


def verify_planted_case(case_name):
    """Run a named planted violation against the real verifier and exit 10 on violation."""
    if case_name == "zero_mod_p_interval":
        # Interval [5, 12) contains 11 == 0 (mod 11)
        ok, reason = verify_all_mod_prod_one(11, [3, 5, 12])
        if not ok:
            print(f"VIOLATION: {case_name}: {reason}")
            raise SystemExit(VIOLATION_EXIT_CODE)
        raise SystemExit(1)
    if case_name == "zero_start_boundary":
        ok, reason = verify_all_mod_prod_one(11, [0, 3, 5])
        if not ok:
            print(f"VIOLATION: {case_name}: {reason}")
            raise SystemExit(VIOLATION_EXIT_CODE)
        raise SystemExit(1)
    if case_name == "wrong_product":
        ok, reason = verify_all_mod_prod_one(11, [3, 5, 7])
        if not ok:
            print(f"VIOLATION: {case_name}: {reason}")
            raise SystemExit(VIOLATION_EXIT_CODE)
        raise SystemExit(1)
    if case_name == "composite_modulus":
        ok, reason = verify_all_mod_prod_one(15, [2, 4, 8])
        if not ok:
            print(f"VIOLATION: {case_name}: {reason}")
            raise SystemExit(VIOLATION_EXIT_CODE)
        raise SystemExit(1)
    raise SystemExit(f"unknown planted case: {case_name}")


def run_self_test():
    """Direction-aware self-test:
    1. Invokes this script with planted violations (including invalid interval containing 0 mod p)
       and verifies each exits with dedicated VIOLATION_EXIT_CODE (10) and emits `VIOLATION:`.
    2. Runs positive control directly on Erdős's 1979 witness (p=11, boundaries=[3, 5, 8]),
       emitting `CONTROL_OK` and exiting 0.
    """
    script_path = os.path.abspath(__file__)
    for case in ("zero_mod_p_interval", "zero_start_boundary", "wrong_product", "composite_modulus"):
        proc = subprocess.run(
            [sys.executable, script_path, "--planted-violation", case],
            capture_output=True,
            text=True,
        )
        if proc.returncode != VIOLATION_EXIT_CODE or "VIOLATION:" not in proc.stdout:
            print(
                f"SELF_TEST_FAIL: planted case {case} exited {proc.returncode} "
                f"(expected {VIOLATION_EXIT_CODE}), stdout={proc.stdout!r}"
            )
            raise SystemExit(1)
        print(f"PLANTED_REJECTED_OK ({case}, rc={proc.returncode}): {proc.stdout.strip()}")

    # Positive control: Erdős 1979 witness (3*4 == 5*6*7 == 1 mod 11)
    ok_ctrl, reason_ctrl = verify_all_mod_prod_one(11, [3, 5, 8], require_len_ge_2=True)
    if not ok_ctrl:
        print(f"SELF_TEST_FAIL: positive control failed: {reason_ctrl}")
        raise SystemExit(1)
    print("CONTROL_OK: Erdos 1979 witness p=11 boundaries=[3, 5, 8] verified (3*4 == 5*6*7 == 1 mod 11)")


def run_full_verification():

    # 1. Known textbook & extended witnesses (exact integer check)
    witnesses = [
        ("erdos_1979_k2", 11, [3, 5, 8], True),
        ("makowski_1983_k3", 17, [2, 6, 12, 16], True),
        ("makowski_len1_k4", 17, [1, 2, 6, 12, 16], False),
        ("primepuzzles_k4", 23, [2, 5, 9, 12, 22], True),
        ("primepuzzles_len1_k5", 23, [1, 2, 5, 9, 12, 22], False),
        ("primepuzzles_k5", 71, [8, 10, 20, 52, 62, 64], True),
        ("primepuzzles_k6", 71, [8, 10, 20, 52, 62, 64, 71], True),
        ("centered_4_4_k2", 89, [41, 45, 49], True),
    ]
    for label, p, bnd, req2 in witnesses:
        ok, msg = verify_all_mod_prod_one(p, bnd, require_len_ge_2=req2)
        if not ok:
            raise SystemExit(f"FAIL witness {label}: {msg}")
        qs = [b - 1 for b in bnd]
        ok_ns, msg_ns = verify_noll_simmons(p, qs)
        if not ok_ns:
            raise SystemExit(f"FAIL noll_simmons equivalence {label}: {msg_ns}")
    print(f"WITNESS_CHECKS_OK: {len(witnesses)} witnesses verified (both AllModProdEqualsOne and Noll-Simmons)")

    # 2. Exact Z[X] ideal intersection I ∩ Z spot-checks
    ideal_expected = [
        ((2, 2), 2),        # Artin-Schreier prime 2 only; 0 valid F_p roots
        ((2, 3), 11),       # Erdős 1979 p=11
        ((4, 6, 4), 34),    # 2 (Artin-Schreier) * 17 (Makowski)
        ((3, 3, 3), 3),     # Constant-Length Theorem (k=d=3): only Artin-Schreier q=3
        ((4, 4, 4), 16),    # Constant k=3, d=4: only 2-power Artin-Schreier (G_clean=1)
        ((2, 2, 2, 2), 2),  # Constant-Length Theorem (k=4>d=2): only Artin-Schreier q=2
    ]
    for lens, exp_G in ideal_expected:
        got_G = exact_ideal_cap_Z(lens)
        if got_G != exp_G:
            raise SystemExit(f"FAIL ideal_cap_Z {lens}: got {got_G}, expected {exp_G}")
    print(f"IDEAL_CAP_Z_CHECKS_OK: {len(ideal_expected)} exact Z[X] HNF ideal generators verified")

    # 3. Exact Wilson involution & centered palindromic A_t theorem checks
    ok_w, msg_w = verify_wilson_involution_small()
    if not ok_w:
        raise SystemExit(f"FAIL Wilson involution: {msg_w}")
    ok_at, msg_at = verify_At_centered_theorem()
    if not ok_at:
        raise SystemExit(f"FAIL A_t theorem: {msg_at}")
    print(f"WILSON_AND_AT_OK: {msg_w}; {msg_at}")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true", help="Run direction-aware planted failure + positive control")
    ap.add_argument("--planted-violation", type=str, default="", help="Internal: run single planted violation case")
    args = ap.parse_args()

    if args.planted_violation:
        verify_planted_case(args.planted_violation)
        return
    if args.self_test:
        run_self_test()
        return
    run_full_verification()


if __name__ == "__main__":
    main()
