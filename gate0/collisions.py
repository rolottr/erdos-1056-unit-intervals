#!/usr/bin/env python3
"""Exact finite checks of factorial witnesses, reciprocal masks and collision profiles."""
from fractions import Fraction
import math
import sys

VIOLATION_EXIT = 10


def need(ok, msg):
    if not ok:
        print(f"VIOLATION: {msg}")
        raise SystemExit(VIOLATION_EXIT)


def is_prime_det(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def odd_primes_up_to(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(3, limit + 1, 2) if sieve[i]]


def verify_fc_vs_len2_lemma(max_p, expected_fc_minima, expected_len2_minima):
    primes = odd_primes_up_to(max_p)
    fc_first = {}
    l2_first = {}
    for p in primes:
        # Check (r+1)!/r! = r+1 != 1 (mod p) for all 1 <= r <= p-2
        for r in range(1, p - 1):
            need((r + 1) % p != 1, f"singleton non-zero unit block at p={p}, r={r}")
        cnt = [0] * p
        cnt[1] = 1  # 0! = 1
        val = 1
        for m in range(1, p):
            val = (val * m) % p
            cnt[val] += 1
        c1_fc = cnt[1]
        max_non1 = max(cnt[2:]) if p > 2 else 0
        m_fc = c1_fc if c1_fc >= max_non1 else max_non1
        c1_l2 = c1_fc - 1
        m_l2 = c1_l2 if c1_l2 >= max_non1 else max_non1
        diff = m_fc - m_l2
        need(diff in (0, 1), f"M_FC - M_len2 out of {{0,1}} at p={p}: {diff}")
        need(
            (diff == 1) == (c1_fc > max_non1),
            f"M_FC - M_len2 == 1 iff r=1 uniquely maximizes failed at p={p}",
        )
        for k in range(1, m_fc):
            if k not in fc_first:
                fc_first[k] = p
        for k in range(1, m_l2):
            if k not in l2_first:
                l2_first[k] = p

    for k, exp_p in expected_fc_minima.items():
        need(fc_first.get(k) == exp_p, f"p_FC({k})={fc_first.get(k)} != {exp_p}")
    for k, exp_p in expected_len2_minima.items():
        need(l2_first.get(k) == exp_p, f"p_len2({k})={l2_first.get(k)} != {exp_p}")
    print(
        f"[1] OK: M_FC vs M_len2 singleton lemma verified on all {len(primes)} odd primes <= {max_p}; "
        f"exact small minima match."
    )
    return len(primes)


def check_interval_witness(p, indices, require_len2, expected_k, expected_res):
    need(is_prime_det(p), f"witness p={p} is not prime")
    need(len(indices) == expected_k + 1, f"p={p}: len(indices)={len(indices)} != {expected_k + 1}")
    # Convert factorial indices r_i to FC Ico boundaries b_i = r_i + 1
    boundaries = [r + 1 for r in indices]
    for i in range(len(boundaries) - 1):
        need(
            boundaries[i] < boundaries[i + 1],
            f"p={p}: non-strictly-monotone boundaries at i={i}",
        )
        if require_len2:
            need(
                boundaries[i + 1] - boundaries[i] >= 2,
                f"p={p}: interval length < 2 at i={i} ({boundaries[i]}..{boundaries[i+1]})",
            )
    need(boundaries[0] >= 1 and boundaries[-1] <= p, f"p={p}: boundaries out of [1, p]")
    if require_len2:
        need(boundaries[0] >= 2, f"p={p}: strict len2 witness starts at 1")

    # Compute exact modular product of each interval I_i = [b_i, b_{i+1}) and verify residue of r_0!
    r0_fac = 1
    for n in range(1, indices[0] + 1):
        r0_fac = (r0_fac * n) % p
    need(r0_fac == expected_res, f"p={p}: {indices[0]}! mod p = {r0_fac} != {expected_res}")

    for i in range(expected_k):
        prod = 1
        for n in range(boundaries[i], boundaries[i + 1]):
            prod = (prod * n) % p
        need(
            prod == 1,
            f"p={p}: interval [{boundaries[i]}, {boundaries[i+1]}) product = {prod} != 1",
        )


def verify_record_witnesses(expected_max_k):
    # Exact M_FC record witnesses (0!..(p-1)!)
    fc_records = [
        (1, 3, 1, [0, 1]),
        (2, 5, 1, [0, 1, 3]),
        (4, 17, 1, [0, 1, 5, 11, 15]),
        (5, 23, 1, [0, 1, 4, 8, 11, 21]),
        (6, 71, 70, [7, 9, 19, 51, 61, 63, 70]),
        (8, 599, 175, [28, 50, 122, 183, 250, 289, 500, 539, 555]),
        (10, 3011, 1, [0, 1, 611, 723, 749, 805, 2205, 2261, 2287, 2399, 3009]),
        (
            12,
            52163,
            1,
            [0, 1, 3924, 7291, 7427, 18519, 24931, 26081, 27231, 33643, 44735, 44871, 52161],
        ),
    ]
    # Exact M_len2 record witnesses (1!..(p-1)!)
    len2_records = [
        (1, 5, 1, [1, 3]),
        (2, 11, 2, [2, 4, 7]),
        (3, 17, 1, [1, 5, 11, 15]),
        (4, 23, 1, [1, 4, 8, 11, 21]),
        (6, 71, 70, [7, 9, 19, 51, 61, 63, 70]),
        (8, 599, 175, [28, 50, 122, 183, 250, 289, 500, 539, 555]),
        (9, 3011, 1, [1, 611, 723, 749, 805, 2205, 2261, 2287, 2399, 3009]),
        (
            10,
            27901,
            20268,
            [2451, 2867, 4768, 10383, 18707, 19589, 19965, 22981, 24673, 26322, 27263],
        ),
        (
            11,
            52163,
            1,
            [1, 3924, 7291, 7427, 18519, 24931, 26081, 27231, 33643, 44735, 44871, 52161],
        ),
        (
            12,
            778699,
            394020,
            [9080, 137131, 163149, 240819, 382404, 473719, 476285, 482827, 486833, 565418, 592882, 624737, 730034],
        ),
    ]
    # Additional 13-index collision witnesses
    extra_m13 = [
        (False, 12, 540307, 1, [0, 1, 16381, 22082, 113459, 137446, 199815, 328094, 340491, 426847, 523925, 539982, 540305]),
        (False, 12, 1239971, 1, [0, 1, 55729, 137593, 445151, 491407, 545590, 619985, 748563, 794819, 1102377, 1184241, 1239969]),
        (False, 12, 1260401, 1, [0, 1, 244927, 305180, 378577, 447341, 496483, 763917, 813059, 881823, 1015473, 1028118, 1260399]),
        (True, 12, 1285969, 860604, [99845, 200320, 400834, 427991, 644753, 734184, 921319, 1028357, 1049609, 1060773, 1104371, 1213944, 1276558]),
    ]

    max_k = 0
    for k, p, res, idxs in fc_records:
        check_interval_witness(p, idxs, False, k, res)
        if k > max_k:
            max_k = k
    for k, p, res, idxs in len2_records:
        check_interval_witness(p, idxs, True, k, res)
        if k > max_k:
            max_k = k
    for req_l2, k, p, res, idxs in extra_m13:
        check_interval_witness(p, idxs, req_l2, k, res)

    need(max_k == expected_max_k, f"max_k={max_k} != {expected_max_k}")
    print(
        f"[2] OK: verified {len(fc_records)} FC records, {len(len2_records)} len>=2 records, "
        f"and {len(extra_m13)} 13-index witnesses through k={max_k} (p up to 1285969)."
    )
    return max_k


def verify_mask_and_fourier(primes_pair, primes_fourier):
    # (a) Exact pairwise uniformity of a/(n+s) on F_p^* x F_p (including poles inv(0)=0)
    for p in primes_pair:
        inv = [0] + [pow(x, p - 2, p) for x in range(1, p)]
        for n1 in range(p):
            for n2 in range(n1 + 1, p):
                seen = [0] * (p * p)
                for a in range(1, p):
                    for s in range(p):
                        u = (a * inv[(n1 + s) % p]) % p
                        v = (a * inv[(n2 + s) % p]) % p
                        seen[u * p + v] += 1
                for u in range(p):
                    for v in range(p):
                        expected = 0 if u == v else 1
                        need(
                            seen[u * p + v] == expected,
                            f"pairwise uniformity failed at p={p}, ({n1},{n2}), ({u},{v}): got {seen[u*p+v]}",
                        )
        # Check the two miss probabilities at h=(p-1)/2: q1 - 2*q2 == 0
        h = (p - 1) // 2
        q1 = Fraction(p - h, p)
        q2 = Fraction((p - h) * (p - h - 1), p * (p - 1))
        need(q1 == Fraction(p + 1, 2 * p), f"q1 formula mismatch at p={p}")
        need(q2 == Fraction(p + 1, 4 * p), f"q2 formula mismatch at p={p}")
        need(q1 - 2 * q2 == 0, f"q1 - 2*q2 != 0 at p={p}")

    # (b) Exact integer-arithmetic check of 2r-1 zero-count mode bound for r=2, 3
    for p in primes_fourier:
        inv = [0] + [pow(x, p - 2, p) for x in range(1, p)]
        # r = 2
        for n1 in range(p):
            for n2 in range(n1 + 1, p):
                for c1 in range(p):
                    for c2 in range(p):
                        if c1 == 0 and c2 == 0:
                            continue
                        # Averaging a in F_p gives p if (c1*inv(n1+s) + c2*inv(n2+s)) == 0 mod p, else 0
                        zero_s = 0
                        for s in range(p):
                            val = (c1 * inv[(n1 + s) % p] + c2 * inv[(n2 + s) % p]) % p
                            if val == 0:
                                zero_s += 1
                        need(
                            zero_s <= 2 * 2 - 1,
                            f"Fourier r=2 bound violated at p={p}, ({n1},{n2}), ({c1},{c2}): {zero_s} > 3",
                        )
        # r = 3 (fixed n1=0 without loss of generality by s-shift invariance)
        for n2 in range(1, p):
            for n3 in range(n2 + 1, p):
                for c1 in range(p):
                    for c2 in range(p):
                        for c3 in range(p):
                            if c1 == 0 and c2 == 0 and c3 == 0:
                                continue
                            zero_s = 0
                            for s in range(p):
                                val = (
                                    c1 * inv[s]
                                    + c2 * inv[(n2 + s) % p]
                                    + c3 * inv[(n3 + s) % p]
                                ) % p
                                if val == 0:
                                    zero_s += 1
                            need(
                                zero_s <= 2 * 3 - 1,
                                f"Fourier r=3 bound violated at p={p}: {zero_s} > 5",
                            )
    print(
        f"[3] OK: exact pairwise uniformity (p in {primes_pair}), half-cut identity q1=2*q2, "
        f"and exact 2r-1 zero-count bound (r=2,3 on p in {primes_fourier}) verified."
    )


# Exact Q(sqrt(5)) arithmetic: (a, b) represents a + b*sqrt(5) with a, b in Fraction
def q5_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q5_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def q5_mul(x, y):
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q5_inv(x):
    norm = x[0] * x[0] - 5 * x[1] * x[1]
    need(norm != 0, "division by zero in Q(sqrt(5))")
    return (x[0] / norm, -x[1] / norm)


def verify_pgf_identities_and_obstructions(expected_bijection_d_half):
    # (a) golden-ratio rational PGF: c = (1+sqrt(5))/2, P(z) = [c/(c+1)]*(c+z)/(c+1-z)
    c = (Fraction(1, 2), Fraction(1, 2))
    one = (Fraction(1), Fraction(0))
    c_plus_1 = q5_add(c, one)
    pref = q5_mul(c, q5_inv(c_plus_1))

    def P_golden(z_frac):
        z = (z_frac, Fraction(0))
        return q5_mul(pref, q5_mul(q5_add(c, z), q5_inv(q5_sub(c_plus_1, z))))

    p1 = P_golden(Fraction(1))
    need(p1 == one, f"P_golden(1)={p1} != 1")
    # P'(1) = P(1)*(1/(c+1) + 1/c)
    dp1 = q5_mul(p1, q5_add(q5_inv(c_plus_1), q5_inv(c)))
    need(dp1 == one, f"P_golden'(1)={dp1} != 1")
    p0 = P_golden(Fraction(0))
    # Verify P(0) = (3 - sqrt(5))/2 > 1/4
    need(p0 == (Fraction(3, 2), Fraction(-1, 2)), f"P_golden(0)={p0} mismatch")
    # Check 3 - sqrt(5) > 1/2 <=> 5/2 > sqrt(5) <=> 25/4 > 5
    need(Fraction(25, 4) > 5, "P_golden(0) > 1/4 check failed")
    for t in [Fraction(0), Fraction(1, 4), Fraction(1, 3), Fraction(1, 2), Fraction(2, 3), Fraction(3, 4), Fraction(1)]:
        diff = q5_sub(q5_mul(P_golden(t), P_golden(Fraction(1) - t)), p0)
        need(diff == (Fraction(0), Fraction(0)), f"P_golden(t)P_golden(1-t) != P(0) at t={t}")

    # (b) Random-bijection obstruction: P(z)=z gives D(1/2)=1/4, Q(1/4)-Q(1/2)=-1/16
    d_bij = Fraction(1, 2) * Fraction(1, 2) - Fraction(0)
    dq_bij = Fraction(1, 4) * Fraction(3, 4) - Fraction(1, 2) * Fraction(1, 2)
    need(d_bij == expected_bijection_d_half, f"bijection D(1/2)={d_bij} != {expected_bijection_d_half}")
    need(dq_bij == Fraction(-1, 16), f"bijection Q(1/4)-Q(1/2)={dq_bij} != -1/16")

    # (c) Two-point comparison on truncated Poisson P_K(z) at lam=1/10 vs lam=1/100
    for K in (2, 3, 4):
        vals = []
        for lam in (Fraction(1, 10), Fraction(1, 100)):
            denom = sum(lam ** m / math.factorial(m) for m in range(1, K + 1))

            def eval_R(t):
                pt = sum((lam * t) ** m / math.factorial(m) for m in range(1, K + 1)) / denom
                p1t = sum((lam * (1 - t)) ** m / math.factorial(m) for m in range(1, K + 1)) / denom
                A = Fraction(1) - p1t
                B = Fraction(1) - pt
                return (A + B - Fraction(1)) / (A * B)

            osc = abs(eval_R(Fraction(1, 4)) - eval_R(Fraction(1, 2)))
            need(osc > 0, f"truncated Poisson K={K}, lam={lam} has zero oscillation")
            vals.append(osc)
        ratio = vals[0] / vals[1]
        need(
            ratio >= Fraction(10 ** K) / Fraction(2),
            f"truncated Poisson K={K} ratio={float(ratio):.3e} < 0.5*10^{K}",
        )
        print(
            f"    truncated Poisson K={K}: osc(0.1)={float(vals[0]):.4e}, "
            f"osc(0.01)={float(vals[1]):.4e}, ratio={float(ratio):.2f}"
        )

    # (d) Verify n == 1 (mod 6) reflection trick excludes p = n + 2
    for n in range(7, 44, 6):
        need((n + 2) % 3 == 0 and (n + 2) > 3, f"n={n} mod 6 did not force 3|(n+2) composite")
        need(n % 2 == 1, f"n={n} not odd")
    print(
        f"[4] OK: Q(sqrt(5)) golden-ratio PGF, bijection obstruction (D(1/2)={float(d_bij):.4f}), "
        f"finite truncated-Poisson comparison, and n=1(mod 6) reflection check verified."
    )


def poly_primitive(a):
    # Integer polynomial primitive part (divide by gcd of all coefficients)
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    if not a or (len(a) == 1 and a[0] == 0):
        return [0]
    g = 0
    for c in a:
        g = math.gcd(g, abs(c))
    if g > 1:
        a = [c // g for c in a]
    if a[-1] < 0:
        a = [-c for c in a]
    return a


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def poly_prem(a, b):
    # Exact integer pseudo-remainder (exact over Q[x] up to nonzero integer factor)
    a = list(a)
    b = poly_primitive(b)
    db = len(b) - 1
    lb = b[-1]
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        da = len(a) - 1
        la = a[-1]
        g = math.gcd(abs(la), abs(lb))
        mul_a = lb // g
        mul_b = la // g
        shift = da - db
        a = [c * mul_a for c in a]
        for i in range(len(b)):
            a[shift + i] -= mul_b * b[i]
        a.pop()
        a = poly_primitive(a)
    return poly_primitive(a if a else [0])


def poly_gcd(a, b):
    a = poly_primitive(a)
    b = poly_primitive(b)
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_prem(a, b)
    return a


def block_poly(start, length):
    p = [1]
    for m in range(start, start + length):
        p = poly_mul(p, [m, 1])
    p[0] -= 1
    return p


def verify_polynomial_and_gcd_obstructions(max_w, max_ab):
    # (a) Adjacent block polynomials share zero nontrivial Q[x] factors for 1 <= w1, w2 <= max_w
    pairs_checked = 0
    for w1 in range(1, max_w + 1):
        p1 = block_poly(1, w1)
        for w2 in range(1, max_w + 1):
            p2 = block_poly(w1 + 1, w2)
            g = poly_gcd(p1, p2)
            need(len(g) == 1, f"nontrivial Q[x] gcd found for (w1={w1}, w2={w2}): deg={len(g)-1}")
            pairs_checked += 1

    # (b) Small-tuple gcd(a!-1, b!-1) for 2 <= a < b <= max_ab:
    # verify exact count (12 hits for max_ab=35), every prime divisor p > 23 satisfies b < p <= 2*b+1,
    # and every prime p > 23 involves a Wilson-special index (b=p-2, b=(p-1)/2, or a+b=p-1).
    facs = [math.factorial(i) - 1 for i in range(max_ab + 1)]
    nontriv_pairs = 0
    primes_seen = set()
    for a in range(2, max_ab):
        for b in range(a + 1, max_ab + 1):
            g = math.gcd(facs[a], facs[b])
            if g > 1:
                nontriv_pairs += 1
                need(is_prime_det(g), f"composite gcd={g} for ({a},{b})")
                need(b < g, f"prime p={g} <= b={b} for ({a},{b})")
                if g > 23:
                    need(g <= 2 * b + 1, f"prime p={g} > 2b+1 for ({a},{b})")
                    is_wilson = (
                        (b == g - 2)
                        or (b == (g - 1) // 2)
                        or (a + b == g - 1 and (a % 2 == 1))
                    )
                    need(
                        is_wilson,
                        f"non-Wilson prime p={g} | gcd({a}!-1, {b}!-1)",
                    )
                primes_seen.add(g)
    need(nontriv_pairs == 12 if max_ab == 35 else nontriv_pairs >= 0, f"unexpected hit count {nontriv_pairs}")
    print(
        f"[5] OK: {pairs_checked} adjacent block polynomial pairs (1<=w1,w2<={max_w}) have trivial Q[x] gcd; "
        f"{nontriv_pairs} gcd(a!-1,b!-1)>1 pairs (2<=a<b<={max_ab}), primes={sorted(primes_seen)} (p>23 implies p<=2b+1)."
    )
    return pairs_checked, nontriv_pairs


def verify_exact_pgf_checkpoints(max_d_half_bound):
    checkpoints = [1009, 10007, 52163]
    for p in checkpoints:
        need(is_prime_det(p), f"checkpoint p={p} not prime")
        cnt = [0] * p
        r = 1
        for m in range(1, p):
            r = (r * m) % p
            cnt[r] += 1
        hist = {}
        for y in range(1, p):
            c = cnt[y]
            hist[c] = hist.get(c, 0) + 1
        denom = p - 1
        p0 = Fraction(hist.get(0, 0), denom)
        p_half = sum(Fraction(v, denom) * (Fraction(1, 2) ** m) for m, v in hist.items())
        p_qtr = sum(Fraction(v, denom) * (Fraction(1, 4) ** m) for m, v in hist.items())
        p_3qtr = sum(Fraction(v, denom) * (Fraction(3, 4) ** m) for m, v in hist.items())
        em1 = sum(Fraction(v * m, denom) for m, v in hist.items())
        em2 = sum(Fraction(v * m * m, denom) for m, v in hist.items())
        need(em1 == 1, f"checkpoint p={p}: E[m]={em1} != 1")
        d_half = p_half * p_half - p0
        dq = p_qtr * p_3qtr - p_half * p_half
        var_m = em2 - Fraction(1)
        need(abs(d_half) <= max_d_half_bound, f"p={p}: |D(1/2)|={float(abs(d_half)):.6f} > {float(max_d_half_bound):.6f}")
        print(
            f"    checkpoint p={p}: P(0)={float(p0):.6f}, D(1/2)={float(d_half):+.6f}, "
            f"Q(1/4)-Q(1/2)={float(dq):+.6f}, Var(m)={float(var_m):.6f}"
        )
    print(f"[6] OK: exact Fraction P(z), D(1/2), Q(1/4)-Q(1/2), Var(m) checkpoints verified.")


def run_all_checks():
    verify_fc_vs_len2_lemma(
        500,
        expected_fc_minima={1: 3, 2: 5, 3: 17, 4: 17, 5: 23, 6: 71},
        expected_len2_minima={1: 5, 2: 11, 3: 17, 4: 23, 5: 71, 6: 71},
    )
    for p in odd_primes_up_to(4000):
        if p < 5:
            continue
        residues = [1] * p
        for n in range(1, p):
            residues[n] = residues[n-1] * n % p
        need(all(residues[n] * residues[p-1-n] % p == (-1 if n%2 == 0 else 1) % p
                 for n in range(p)), f"Wilson reflection at {p}")
        need(residues[p-2] == 1, f"singleton extension at {p}")
        for n in range(3, (p-1)//2, 2):
            if residues[n] == 1:
                need(residues[p-1-n] == 1, f"reflected hit at {p}")
    verify_record_witnesses(12)
    verify_mask_and_fourier([5, 7, 11], [5, 7])
    verify_pgf_identities_and_obstructions(Fraction(1, 4))
    verify_polynomial_and_gcd_obstructions(8, 35)
    verify_exact_pgf_checkpoints(Fraction(1, 50))
    print("ALL_CHECKS_PASSED")


def run_self_test(exit_on_planted=True):
    # Positive control: run the full real verifier suite
    run_all_checks()
    print("CONTROL_OK")

    # Planted failure 1: corrupt boundary in p=52163 witness (real checker must exit 10)
    try:
        check_interval_witness(
            52163,
            [0, 1, 3925, 7291, 7427, 18519, 24931, 26081, 27231, 33643, 44735, 44871, 52161],
            False,
            12,
            1,
        )
    except SystemExit as exc:
        if exc.code != VIOLATION_EXIT:
            raise SystemExit(1)
    else:
        raise SystemExit("planted failure 1 (corrupted p=52163 witness) did not fire")

    # Planted failure 2: tighten checkpoint |D(1/2)| bound below actual value at p=1009
    try:
        verify_exact_pgf_checkpoints(Fraction(1, 1000000))
    except SystemExit as exc:
        if exc.code != VIOLATION_EXIT:
            raise SystemExit(1)
    else:
        raise SystemExit("planted failure 2 (over-tight D(1/2) bound) did not fire")

    # Planted failure 3: wrong expected FC minimum p_FC(2) = 11 instead of 5
    try:
        verify_fc_vs_len2_lemma(
            20,
            expected_fc_minima={1: 3, 2: 11},
            expected_len2_minima={1: 5, 2: 11},
        )
    except SystemExit as exc:
        if exc.code != VIOLATION_EXIT:
            raise SystemExit(1)
    else:
        raise SystemExit("planted failure 3 (wrong p_FC(2)=11) did not fire")

    if exit_on_planted:
        # Final direct planted fault so --self-test exits with dedicated non-zero code 10
        check_interval_witness(11, [2, 4, 8], True, 2, 2)


def main():
    if "--self-test-control" in sys.argv:
        run_self_test(exit_on_planted=False)
    elif "--self-test" in sys.argv:
        run_self_test(exit_on_planted=True)
    else:
        run_all_checks()


if __name__ == "__main__":
    main()
