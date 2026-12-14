// Full good-reduction search over the five-element residue field.
#include <algorithm>
#include <cstdio>
using namespace std;
inline int r(int i) { return (i % 5 + 5) % 5; }
inline int inv(int i) { return r(i * i * i); }
int matrixRank(int M[12][6], int n, int cap) {
  int a = 0;
  for (int j = 0; j < n; j++) {
    int b = a;
    while (b < 12 && r(M[b][j]) == 0)
      b++;
    if (b >= 12)
      continue;
    if (a + 1 > cap)
      return a + 1;
    int v = inv(r(M[b][j]));
    for (int k = j; k < n; k++) {
      swap(M[b][k], M[a][k]);
      M[a][k] = r(M[a][k] * v);
    }
    for (int i = a + 1; i < 12; i++) {
      int z = r(M[i][j]);
      if (z)
        for (int k = j; k < n; k++)
          M[i][k] = r(M[i][k] - z * M[a][k]);
    }
    a++;
  }
  return a;
}
#ifndef TWIST
#define TWIST 1
#endif
int main() {
  int npure = 0, npass = 0;
  int P[45];
  for (int j = 0; j < (1 << 24); j++) {
    int a[3], c[3], f[3], h[3], A = 1, C = 1;
    for (int i = 0; i < 3; i++) {
      a[i] = 1 + ((j >> (2 * i)) & 3);
      A = r(A * a[i]);
      c[i] = 1 + ((j >> (2 * i + 6)) & 3);
      C = r(C * c[i]);
      f[i] = 1 + ((j >> (2 * i + 12)) & 3);
      h[i] = 1 + ((j >> (2 * i + 18)) & 3);
    }
    int b[3], d[3], E[3], G[3];
    for (int i = 0; i < 3; i++) {
      int m = (i + 1) % 3, k = (i + 2) % 3;
      b[i] = r(-a[i] * a[m] * inv(r(TWIST * c[k] * h[i])));
      d[m] = r(-c[k] * c[m] * inv(r(TWIST * a[i] * f[i])));
      E[k] = r(c[k] * h[i] * inv(f[i]));
      G[k] = r(a[m] * f[m] * inv(h[i]));
    }
    for (int z = 1; z <= 4; z++) {
      for (int i = 0; i < 3; i++) {
        int m = (i + 1) % 3;
        int u = i == 0 ? inv(z) : 1;
        P[3 * i] = u;
        P[3 * i + 1] = r(u * a[i]);
        P[3 * i + 2] = r(u * b[i]);
        P[9 + 3 * i] = 1;
        P[9 + 3 * i + 1] = c[i];
        P[9 + 3 * i + 2] = d[i];
        int l = inv(r(u * c[m]));
        P[18 + 3 * i] = l;
        P[18 + 3 * i + 1] = r(l * E[i] * C * inv(z));
        P[18 + 3 * i + 2] = r(l * f[i]);
        int p = inv(r(u * a[i]));
        P[27 + 3 * i] = p;
        P[27 + 3 * i + 1] = r(p * G[i] * A * inv(z));
        P[27 + 3 * i + 2] = r(p * h[i]);
        for (int k = 0; k < 3; k++)
          P[36 + 3 * i + k] = inv(u);
      }
#include "rank.inc"
      int M[12][6];
      for (int i = 0; i < 12; i++)
        for (int k = 0; k < 6; k++)
          M[i][k] = mat[i][k];
      int rl = matrixRank(M, 3, 3);
      if (matrixRank(mat, 6, rl + 1) > rl + 1)
        continue;
      npass++;
      printf("%d %d %d\n", j, z, rl);
    }
  }
  fprintf(stderr, "pure %d rank %d\n", npure, npass);
}
