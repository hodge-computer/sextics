#include "eval.inc"
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using U = uint8_t;
static U mult[25][25], plusT[25][25], minusT[25][25], P[24], lg[25], inv[25];
static int qr[25][25][25];
inline int A(int a, int b) { return plusT[a][b]; }
inline int S(int a, int b) { return minusT[a][b]; }
inline int M(int a, int b) { return mult[a][b]; }
void init() {
  for (int i = 0; i < 25; i++)
    for (int j = 0; j < 25; j++) {
      int a = i % 5, b = i / 5, c = j % 5, d = j / 5;
      mult[i][j] = (a * c + 2 * b * d) % 5 + 5 * ((a * d + b * c) % 5);
      plusT[i][j] = (a + c) % 5 + 5 * ((b + d) % 5);
      minusT[i][j] = (a + 5 - c) % 5 + 5 * ((b + 5 - d) % 5);
      if (mult[i][j] == 1)
        inv[i] = j;
    }
  int y = 1;
  for (int i = 0; i < 24; i++) {
    P[i] = y;
    lg[y] = i;
    y = M(y, 7);
    if (i != 23)
      assert(y != 1);
  }
  assert(y == 1);
  for (int u = 0; u < 25; u++)
    for (int v = 0; v < 25; v++)
      for (int w = 0; w < 25; w++)
        for (int x = 1; x <= 24; x++)
          if (!A(M(A(M(u, x), v), x), w))
            qr[u][v][w] |= 1 << x;
}
struct Row {
  int u, v, w;
};
inline Row cross(Row x, Row y) {
  return {S(M(x.v, y.w), M(x.w, y.v)), S(M(x.w, y.u), M(x.u, y.w)),
          S(M(x.u, y.v), M(x.v, y.u))};
}
inline int dot(Row x, Row y) {
  return A(A(M(x.u, y.u), M(x.v, y.v)), M(x.w, y.w));
}
inline int nonzero(Row r) { return r.u | r.v | r.w; }
inline int cell(const U *h, int c) {
  int total = 0;
  for (int t = offsets[c]; t < offsets[c + 1]; t++) {
    int exponent = 0;
    for (int j = 0; j < 9; j++)
      exponent += h[j] * direct[t][j];
    total = A(total, M(P[exponent % 24], direct[t][9]));
  }
  return total;
}
// Recheck every output using the original coefficients in the H basis.
void verify(const U *h) {
  assert(cell(h, 0) == 0);
  int mat[7][5];
  for (int i = 0; i < 7; i++)
    for (int j = 0; j < 5; j++)
      mat[i][j] = cell(h, i * 5 + j + 1);
  for (int j = 0; j < 5; j++) {
    int i = j;
    while (i < 7 && !mat[i][j])
      i++;
    if (i == 7)
      return;
    for (int k = j; k < 5; k++)
      swap(mat[i][k], mat[j][k]);
    for (int t = j + 1; t < 7; t++) {
      int c = mat[t][j];
      for (int k = j + 1; k < 5; k++)
        mat[t][k] = S(M(mat[j][j], mat[t][k]), M(c, mat[j][k]));
    }
  }
  assert(false && "Unexpected full-rank output");
}

FILE *out;
unsigned long long count0 = 0, count1 = 0, count2 = 0, count3 = 0;
inline void emit(int p0, int p1, int p2, int p3, int a, int b, int c, int k,
                 int x) {
  const int v[] = {p0, p1, p2, p3, lg[a], lg[b], lg[c], lg[k], lg[x]};
  U h[9];
  for (int i = 0; i < 9; i++) {
    int t = 0;
    for (int j = 0; j < 9; j++)
      t += v[j] * HLOG[i][j];
    h[i] = t % 24;
  }
  verify(h);
  auto written = fwrite(h, 1, 9, out);
  assert(written == 9);
  count3++;
}
struct Tail {
  int q0, w5, d2, w2;
};
int main(int argc, char **argv) {
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
  assert(argc == 3);
  init();
  int idx = atoi(argv[1]), nt = 6;
  out = fopen(argv[2], "wb");
  assert(out);
  for (int p0 = 0; p0 < 24; p0++)
    for (int p1 = 0; p1 < 24; p1++)
      for (int p2 = 0; p2 < 24; p2++) {
        int t = A(S(A(1, P[p0]), P[p1]), P[p2]);
        if (!t)
          continue;
        if (count0++ % nt != idx)
          continue;

        int p3 = lg[t];
        PRODUCE
        assert(Z00 == 1 && Z02 == 1 && Z31 == 1);
        // Eliminate columns 0 and 1 using rows 0 and 3.
        int d5 = S(Z52, A(Z50, M(Z51, Z32)));
        Tail tail[25][25];
        for (int c = 1; c <= 24; c++)
          for (int k = 1; k <= 24; k++) {
            int q0 = Z04, w5 = S(Z54, A(M(Z50, q0), M(Z51, Z34)));
            int d2 = S(Z22, A(Z20, M(Z21, Z32))),
                w2 = S(Z24, A(M(Z20, q0), M(Z21, Z34)));
            tail[c][k] = {q0, w5, d2, w2};
          }
        for (int a = 1; a <= 24; a++)
          for (int b = 1; b <= 24; b++) {
            int ib = inv[b];
            int p_0 = Z03, p_3 = Z33;
            int v5 = S(Z53, A(M(Z50, p_0), M(Z51, p_3)));
            int d1 = S(Z12, A(Z10, M(Z11, Z32))),
                v1 = S(Z13, A(M(Z10, p_0), M(Z11, p_3)));
            int U0 = S(M(d5, v1), M(v5, d1));
            int U1 = M(SLOPE14, d5);
            int U2 = S(0, M(U1, SLOPE23));
            for (int c = 1; c <= 24; c++)
              for (int k = 1; k <= 24; k++) {
                int x = 0;
                auto [q0, w5, d2, w2] = tail[c][k];
                int w1 = S(Z14, A(M(Z10, q0), M(Z11, Z34)));
                int v2 = S(Z23, A(M(Z20, p_0), M(Z21, p_3)));
                int V0 = S(M(w1, d5), M(w5, d1));
                int W0 = S(M(v5, w1), M(w5, v1));
                int u0 = A(S(M(U0, w2), M(V0, v2)), M(W0, d2));
                int u1 = S(M(SLOPE14, M(v5, d2)), A(M(V0, SLOPE23), M(U1, v2)));
                // Coefficients of det(r5,r1,r2) as a polynomial of degree at
                // most two in x.
                int roots = qr[U2][u1][u0];
                if (!roots)
                  continue;
                while (roots) {
                  x = __builtin_ctz(roots);
                  roots &= roots - 1;
                  count1++;
                  int ix = inv[x];
                  Row r5{d5, v5, w5}, r1{d1, v1, A(w1, M(SLOPE14, x))},
                      r2{d2, A(v2, M(SLOPE23, x)), w2};
                  assert(dot(cross(r5, r1), r2) == 0);
                  Row n = cross(r5, r1);
                  if (!nonzero(n)) {
                    n = cross(r5, r2);
                    if (!nonzero(n))
                      n = cross(r1, r2);
                  }
                  Row r6{S(Z62, A(Z60, M(Z61, Z32))),
                         S(Z63, A(M(Z60, p_0), M(Z61, p_3))),
                         S(Z64, A(M(Z60, q0), M(Z61, Z34)))};
                  if (dot(n, r6))
                    continue;
                  count2++;
                  if (!nonzero(n)) {
                    n = cross(r5, r6);
                    if (!nonzero(n))
                      n = cross(r1, r6);
                    if (!nonzero(n))
                      n = cross(r2, r6);
                  }
                  Row r4{S(Z42, A(Z40, M(Z41, Z32))),
                         S(Z43, A(M(Z40, p_0), M(Z41, p_3))),
                         S(Z44, A(M(Z40, q0), M(Z41, Z34)))};
                  if (!dot(n, r4))
                    emit(p0, p1, p2, p3, a, b, c, k, x);
                }
              }
          }
      }
  auto status = fclose(out);
  assert(!status);
  printf("shard %d/%d pure %llu rank1 %llu rank2 %llu rank3 %llu\n", idx, nt,
         count0, count1, count2, count3);
}
