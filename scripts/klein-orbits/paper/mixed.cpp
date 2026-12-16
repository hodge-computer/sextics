// Evaluate two linear forms on the transformed mixed term over F_(5^6).
// The first 36-term contraction pairs quartics on X with quadrics on Y.
// The second reverses X and Y. Keep the three possible relative square scalars.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
using F = int16_t;
constexpr int order = 15624;
F zech[order];  // log(1 + gen^j), with -1 for zero
inline F mul(F a, F b) {
    if (a < 0 || b < 0) return -1;
    int c = a + b;
    return c >= order ? c - order : c;
}
inline F add(F a, F b) {
    if (a < 0) return b;
    if (b < 0) return a;
    int i = a - b;
    return mul(b, zech[i < 0 ? i + order : i]);
}
template <size_t N> using Row = array<F, N>;
template <size_t N> void read_row(Row<N>& a) {
    for (F& x : a) {
        cin >> x;
        assert(cin && -1 <= x && x < order);
    }
}
struct Data {
    Row<36> quad;
    Row<90> quart;
};
struct Perm {
    Row<21> index, factor;
    Data operator()(const Data& d) const {
        Data out;
        for (int r = 0; r < 6; ++r) {
            for (int j = 0; j < 6; ++j)
                out.quad[6*r+index[j]] = mul(d.quad[6*r+j], factor[j]);
            for (int j = 0; j < 15; ++j)
                out.quart[15*r+index[6+j]] = mul(d.quart[15*r+j], factor[6+j]);
        }
        return out;
    }
};
struct Dual {
    Row<36> quad, c[2];
};
Row<90> tests[2][2];
Dual contract(const Data& d, int side) {
    Dual out;
    out.quad = d.quad;
    for (int s = 0; s < 2; ++s)
        for (int r = 0; r < 6; ++r)
            for (int j = 0; j < 6; ++j) {
                F x = -1;
                for (int i = 0; i < 15; ++i)
                    x = add(x, mul(tests[s][side][6*i+j], d.quart[15*r+i]));
                out.c[s][6*r+j] = x;
            }
    return out;
}
inline F dot(const Row<36>& a, const Row<36>& b) {
    F s = -1;
    for (int i = 0; i < 36; ++i) s = add(s, mul(a[i], b[i]));
    return s;
}
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    for (F& x : zech) {
        cin >> x;
        assert(cin && -1 <= x && x < order);
    }
    Row<3> square;
    read_row(square);
    for (auto& t : tests) for (auto& a : t) read_row(a);
    Perm perm[21];
    for (auto& p : perm) {
        read_row(p.index);
        read_row(p.factor);
        array<bool, 21> seen{};
        for (int i = 0; i < 21; ++i) {
            int j = p.index[i];
            assert(j >= 0 && j < (i < 6 ? 6 : 15));
            if (i >= 6) j += 6;
            assert(!seen[j]);
            seen[j] = true;
        }
    }
    int m, n;
    cin >> m >> n;
    assert(m == 324 && n == 18000);
    vector<Dual> left, right;
    left.reserve(m);
    right.reserve(21 * n);
    for (int i = 0; i < m+n; ++i) {
        Data d;
        read_row(d.quad);
        read_row(d.quart);
        if (i < m) left.push_back(contract(d, 0));
        else for (const auto& p : perm) right.push_back(contract(p(d), 1));
    }
    cin >> ws;
    assert(cin.eof());
    long long passes = 0;
    for (int j = 0; j < int(right.size()); ++j) {
        const Dual& y = right[j];
        for (int i = 0; i < m; ++i) {
            const Dual& x = left[i];
            F u = dot(x.c[0], y.quad), v = dot(y.c[0], x.quad);
            // Scaling Y by c^k multiplies the two bidegrees by c^(2k)
            // and c^(4k). Cancel the common unit c^(2k) in both tests.
            for (int k = 0; k < 3; ++k) {
                if (add(u, mul(square[k], v)) >= 0) continue;
                ++passes;
                F a = dot(x.c[1], y.quad), b = dot(y.c[1], x.quad);
                if (add(a, mul(square[k], b)) >= 0) continue;
                cout << i << ' ' << j/21 << ' ' << j%21 << ' ' << k << '\n';
            }
        }
    }
    cout << "count " << passes << '\n';
}
