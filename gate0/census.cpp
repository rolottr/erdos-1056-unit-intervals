#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
constexpr int limit = 2200000;
using Hist = array<uint64_t, 14>;

void require(bool ok, const char* message) {
    if (!ok) {
        cerr << "VIOLATION: " << message << endl;
        exit(10);
    }
}

struct Summary {
    Hist generic{}, special{}, positive{}, full{};
    uint64_t primes = 0, terms = 0;
    int hits = 0, strict_hits = 0;

    void merge(const Summary& other) {
        primes += other.primes;
        terms += other.terms;
        hits += other.hits;
        strict_hits += other.strict_hits;
        for (size_t j = 0; j < full.size(); ++j) {
            generic[j] += other.generic[j];
            special[j] += other.special[j];
            positive[j] += other.positive[j];
            full[j] += other.full[j];
        }
    }
};

struct Peaks { int full, positive; };

Peaks scan(uint32_t p, vector<uint8_t>& count, Summary* summary) {
    fill_n(count.begin(), p, 0);
    uint64_t reciprocal = uint64_t((__uint128_t(1) << 64) / p);
    uint32_t f = 1, middle = 0;
    int peak = 0;
    for (uint32_t i = 1; i < p; ++i) {
        // The product is below 2^64. Flooring the reciprocal loses less
        // than one quotient unit, so a single subtraction suffices.
        uint64_t x = uint64_t(f) * i;
        uint64_t q = uint64_t((__uint128_t(x) * reciprocal) >> 64);
        uint64_t r = x - q * p;
        f = uint32_t(r >= p ? r - p : r);
        if (i == (p-1)/2) middle = f;
        int n = ++count[f];
        if (n > peak) peak = n;
        require(n <= 17, "unexpected multiplicity");
    }
    require(f == p-1, "Wilson endpoint");
    int full = max(peak, int(++count[1]));
    require(full <= 17, "unexpected full multiplicity");
    if (!summary) return {full, peak};
    Summary& s = *summary;
    require(full <= 13, "full multiplicity exceeds 13");
    s.primes++;
    s.terms += p;
    s.hits += full == 13;
    s.strict_hits += peak == 13;
    if (p >= 5 && p <= 2000000) {
        ++s.full[full];
        ++s.positive[peak];
        for (uint32_t y = 1; y < p; ++y) ++s.generic[count[y]];
        auto move = [&](uint32_t y) {
            --s.generic[count[y]];
            ++s.special[count[y]];
        };
        move(1);
        move(p-1);
        if (p % 4 == 1) {
            require(uint64_t(middle)*middle % p == p-1, "Wilson midpoint");
            move(middle);
            move(p-middle);
        }
    }
    return {full, peak};
}

void emit(const char* label, const Hist& hist) {
    cout << label;
    for (auto v : hist) cout << ' ' << v;
    cout << '\n';
}

void samples() {
    constexpr int top = 20000000;
    vector<bool> composite(top+1);
    array<vector<int>, 9> families;
    int stride = 0, safe = 0;
    for (int p = 2; p <= top; ++p) {
        if (composite[p]) continue;
        if (p <= top/p)
            for (int n = p*p; n <= top; n += p) composite[n] = true;
        if (p < 5) continue;
        if (p > 2000000 && stride++ % 500 == 0) families[0].push_back(p);
        int rest = p-1, family = 0;
        for (int d : {2, 3, 5, 7}) {
            while (rest % d == 0) rest /= d;
            if (d > 2) {
                ++family;
                if (rest == 1) families[family].push_back(p);
            }
        }
        if (!composite[(p-1)/2]) {
            if (p <= 2000000 || safe % 100 == 0) families[4].push_back(p);
            ++safe;
        }
        if (p >= 61) {
            int hits = 0;
            uint64_t f = 1;
            for (int n = 2; n <= 60; ++n) {
                f = f*n % p;
                hits += f == 1 || f == uint64_t(p-1);
            }
            if (hits) families[5].push_back(p);
            if (hits >= 2) families[6].push_back(p);
        }
        if (p <= 50000) {
            uint64_t p2 = uint64_t(p)*p, f = 1;
            for (int n = 2; n < p; ++n) f = f*n % p2;
            int w = int((f+1) % p2 / p);
            if (min(w, p-w) <= 10) families[7].push_back(p);
        }
        if (10426000 <= p && p <= 10430000) families[8].push_back(p);
    }

    for (const auto& primes : families) {
        vector<Peaks> peaks(primes.size());
        #pragma omp parallel
        {
            vector<uint8_t> counts(primes.back());
            #pragma omp for schedule(dynamic, 4)
            for (size_t j = 0; j < primes.size(); ++j)
                peaks[j] = scan(primes[j], counts, nullptr);
        }
        array<int, 18> full{}, positive{};
        for (auto v : peaks) {
            ++full[v.full];
            ++positive[v.positive];
        }
        cout << "sample " << primes.size();
        for (int n : full) cout << ' ' << n;
        for (int n : positive) cout << ' ' << n;
        cout << '\n';
    }
    for (int p : {5, 13, 563, 719, 5039, 39916801, 10428007, 34614961, 169916011}) {
        for (int d = 2; d <= p/d; ++d) require(p%d != 0, "composite landmark");
        vector<uint8_t> counts(p);
        auto result = scan(p, counts, nullptr);
        cout << "landmark " << p << ' ' << result.full << ' ' << result.positive << '\n';
    }
}

int main(int argc, char** argv) {
    if (argc == 2 && string(argv[1]) == "--fault") {
        vector<uint8_t> counts(5);
        Summary sample;
        require(scan(5, counts, &sample).full == 2, "wrong multiplicity at 5");
        return 0;
    }
    if (argc == 2 && string(argv[1]) == "--samples") {
        samples();
        return 0;
    }
    require(argc == 1, "unexpected argument");
    vector<bool> composite(limit+1);
    vector<int> primes;
    for (int p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        if (p != 2) primes.push_back(p);
        if (p <= limit/p)
            for (int n = p*p; n <= limit; n += p) composite[n] = true;
    }
    Summary total;
    vector<Peaks> peaks(primes.size());
    #pragma omp parallel
    {
        vector<uint8_t> counts(limit);
        Summary local;
        #pragma omp for schedule(dynamic, 32)
        for (size_t i = 0; i < primes.size(); ++i)
            peaks[i] = scan(primes[i], counts, &local);
        #pragma omp critical
        total.merge(local);
    }
    int a = 0, b = 0;
    for (size_t i = 0; i < primes.size(); ++i) {
        auto [full, positive] = peaks[i];
        if (full > a) cout << "full " << primes[i] << ' ' << full << '\n';
        if (positive > b) cout << "positive " << primes[i] << ' ' << positive << '\n';
        a = max(a, full);
        b = max(b, positive);
    }
    cout << "totals " << total.primes << ' ' << total.terms << ' '
         << total.hits << ' ' << total.strict_hits << '\n';
    emit("hist_M_all", total.full);
    emit("hist_M_ge2", total.positive);
    emit("hist_generic_all", total.generic);
    emit("hist_wilson_all", total.special);
}
