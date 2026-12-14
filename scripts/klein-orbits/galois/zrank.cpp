#include <algorithm>
#include <cstdio>
using namespace std;
inline int ffsum(int a, int b) {
  if (a == M)
    return b;
  if (b == M)
    return a;
  int t = zech[b - a + (b < a ? M : 0)];
  if (t == M)
    return M;
  return a + t >= M ? a + t - M : a + t;
}
bool rankok(int P[12][6]) {
  int r = 0, d = 0;
  for (int j = 0; j < 6; j++) {
    int i = r;
    while (i < 12 && P[i][j] == M)
      i++;
    if (i == 12)
      continue;
    if (j < 3)
      d++;
    if (++r > d + 1)
      return false;
    int v = P[i][j];
    swap(P[i][j], P[r - 1][j]);
    for (int k = j + 1; k < 6; k++) {
      swap(P[i][k], P[r - 1][k]);
      int b = P[r - 1][k];
      if (b != M)
        P[r - 1][k] = (b + M + M / 2 - v) % M;
    }
    if (j == 5)
      break;
    for (i = r; i < 12; i++) {
      int b = P[i][j];
      if (b == M)
        continue;
      for (int k = j + 1; k < 6; k++) {
        int a = P[r - 1][k];
        if (a != M)
          P[i][k] = ffsum(P[i][k], (a + b) % M);
      }
    }
  }
  return true;
}
