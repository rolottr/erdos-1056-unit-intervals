#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAX_SUPPORTED_PRIME 2000000000ULL /* < 2^31 for carry-safe 32-bit Montgomery mul */

static int parse_u32_bounded(const char *s, uint32_t *out) {
    if (!s || !*s || *s == '-') return 0;
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno != 0 || end == s || *end != '\0' || v < 3ULL || v > MAX_SUPPORTED_PRIME) {
        return 0;
    }
    *out = (uint32_t)v;
    return 1;
}

static inline uint32_t mont_inv32(uint32_t p) {
    uint32_t inv = 1;
    for (int i = 0; i < 5; i++) {
        inv *= 2u - p * inv;
    }
    return -inv; /* -p^{-1} mod 2^32 */
}

static inline uint32_t mont_mul(uint32_t a, uint32_t b, uint32_t p, uint32_t pinv) {
    uint64_t t = (uint64_t)a * b;
    uint32_t u = (uint32_t)t * pinv;
    uint64_t res = (t + (uint64_t)u * p) >> 32;
    if (res >= p) res -= p;
    return (uint32_t)res;
}

static void report_prime(uint32_t p, uint8_t *cnt, int min_k_to_print, int *best_k, int *best_ns) {
    uint32_t pinv = mont_inv32(p);
    uint32_t R = (uint32_t)((1ULL << 32) % p);
    uint32_t f = R;
    uint32_t r_mont = R;

    memset(cnt, 0, p);
    uint8_t max_c = 0;
    uint32_t best_val = 0;

    for (uint32_t r = 1; r < p; r++) {
        f = mont_mul(f, r_mont, p, pinv);
        uint8_t c = ++cnt[f];
        if (c > max_c) {
            max_c = c;
            best_val = f;
        }
        r_mont += R;
        if (r_mont >= p) r_mont -= p;
    }

    /* Check Noll-Simmons count (includes 0! = 1, whose mont rep is R) */
    uint8_t ns_at_1 = cnt[R] + 1;
    uint8_t max_ns = max_c;
    uint32_t best_ns_val = best_val;
    if (ns_at_1 > max_ns) {
        max_ns = ns_at_1;
        best_ns_val = R;
    }

    int k = (int)max_c - 1; /* number of consecutive intervals in [2, p] */
    int improved_k = (k > *best_k);
    int improved_ns = ((int)max_ns > *best_ns);

    if (improved_k || improved_ns || k >= min_k_to_print) {
        /* Reconstruct exact indices with standard mod arithmetic for verification */
        uint32_t target_k_res = mont_mul(best_val, 1, p, pinv);
        uint32_t target_ns_res = mont_mul(best_ns_val, 1, p, pinv);

        if (improved_k || k >= min_k_to_print) {
            if (improved_k) *best_k = k;
            printf("RECORD_K k=%d p=%u res=%u (p-res=%u, res^2 mod p=%llu) b=[",
                   k, p, target_k_res, p - target_k_res,
                   ((unsigned long long)target_k_res * target_k_res) % p);
            uint64_t ff = 1;
            int first = 1;
            for (uint32_t r = 1; r < p; r++) {
                ff = (ff * r) % p;
                if ((uint32_t)ff == target_k_res) {
                    if (!first) printf(", ");
                    printf("%u", r + 1);
                    first = 0;
                }
            }
            printf("]\n");
            fflush(stdout);
        }
        if (improved_ns) {
            *best_ns = (int)max_ns;
            printf("RECORD_NS ns=%u p=%u res=%u q=[",
                   max_ns, p, target_ns_res);
            uint64_t ff = 1;
            int first = 1;
            if (target_ns_res == 1) {
                printf("0");
                first = 0;
            }
            for (uint32_t r = 1; r < p; r++) {
                ff = (ff * r) % p;
                if ((uint32_t)ff == target_ns_res) {
                    if (!first) printf(", ");
                    printf("%u", r);
                    first = 0;
                }
            }
            printf("]\n");
            fflush(stdout);
        }
    }
}

static int is_prime_u32(uint32_t n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    if (n % 3 == 0) return n == 3;
    for (uint64_t d = 5; d * d <= n; d += 6) {
        if (n % d == 0 || n % (d + 2) == 0) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage:\n  %s scan <P_MAX>\n  %s single <p1> [p2 ...]\n", argv[0], argv[0]);
        return 2;
    }

    if (strcmp(argv[1], "single") == 0) {
        int best_k = 0, best_ns = 0;
        for (int i = 2; i < argc; i++) {
            uint32_t p = 0;
            if (!parse_u32_bounded(argv[i], &p)) {
                fprintf(stderr, "Error: prime must be an integer in [3, %llu], got '%s'\n",
                        (unsigned long long)MAX_SUPPORTED_PRIME, argv[i]);
                return 2;
            }
            if (!is_prime_u32(p)) {
                fprintf(stderr, "Skipping non-odd-prime %u\n", p);
                continue;
            }
            uint8_t *cnt = (uint8_t *)malloc(p);
            if (!cnt) { perror("malloc"); return 1; }
            report_prime(p, cnt, 0, &best_k, &best_ns);
            free(cnt);
        }
        return 0;
    }

    if (strcmp(argv[1], "scan") == 0) {
        uint32_t pmax = 0;
        if (!parse_u32_bounded(argv[2], &pmax)) {
            fprintf(stderr, "Error: P_MAX must be an integer in [3, %llu], got '%s'\n",
                    (unsigned long long)MAX_SUPPORTED_PRIME, argv[2]);
            return 2;
        }
        uint8_t *is_comp = (uint8_t *)calloc((size_t)pmax + 1, 1);
        uint8_t *cnt = (uint8_t *)malloc((size_t)pmax + 1);
        if (!is_comp || !cnt) { perror("malloc"); return 1; }

        for (uint64_t i = 2; i * i <= pmax; i++) {
            if (!is_comp[i]) {
                for (uint64_t j = i * i; j <= pmax; j += i) is_comp[j] = 1;
            }
        }

        int best_k = 0, best_ns = 0;
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);

        for (uint32_t p = 3; p <= pmax; p += 2) {
            if (is_comp[p]) continue;
            report_prime(p, cnt, 999, &best_k, &best_ns);
        }

        clock_gettime(CLOCK_MONOTONIC, &t1);
        double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
        printf("DONE scan up to %u in %.3f s (best_k=%d, best_ns=%d)\n", pmax, dt, best_k, best_ns);
        free(is_comp);
        free(cnt);
        return 0;
    }

    fprintf(stderr, "Unknown mode %s\n", argv[1]);
    return 2;
}
