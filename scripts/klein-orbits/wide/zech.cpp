// Exact column echelon elimination in F_{5^6}.
// Zero is coded by 0 and a nonzero element g^r by r+1.
// The caller supplies the code of 1+g^j as zech[j].
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using T = uint16_t;
constexpr int p = 15624;
constexpr int nrows = 2772;
T zech[p];
inline T add(T a, T b) {
  if (!a || !b)
    return a + b;
  int j = a - b;
  if (j < 0)
    j += p;
  int k = zech[j];
  if (!k)
    return 0;
  k += b - 1;
  return k > p ? k - p : k;
}
inline T mul(T a, T b) {
  if (!a || !b)
    return 0;
  int k = a + b - 1;
  return k > p ? k - p : k;
}
vector<T> piv[nrows];
int rankm = 0;
int main() {
  for (int i = 0; i < p; i++)
    cin >> zech[i];
  int n;
  while (cin >> n) {
    for (int i = 0; i < n; i++) {
      int nterms;
      cin >> nterms;
      assert(cin);
      vector<T> col(nrows);
      for (int j = 0; j < nterms; j++) {
        int row, val;
        cin >> row >> val;
        assert(cin && row >= 0 && row < nrows && val > 0 && val <= p);
        col[row] = add(col[row], val);
      }
      for (int k = 0; k < nrows; k++) {
        if (!col[k])
          continue;
        if (piv[k].empty()) {
          T inv = col[k] == 1 ? 1 : p + 2 - col[k];
          for (int h = k; h < nrows; h++)
            col[h] = mul(col[h], inv);
          assert(col[k] == 1);
          piv[k] = std::move(col);
          rankm++;
          break;
        }
        T factor = mul(p / 2 + 1, col[k]);
        for (int h = k; h < nrows; h++)
          col[h] = add(col[h], mul(factor, piv[k][h]));
        assert(!col[k]);
      }
    }
    cout << rankm << endl;
  }
}
