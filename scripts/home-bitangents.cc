// Sign of the product of the 28 bitangents, evaluated separately on each
// real sheet. See §2.4A of docs/02-explicit-constructions.md. This arithmetic
// is used offline for the homepage illustration only.
#include <array>
#include <gmpxx.h>

using Real = mpf_class;
using Form = std::array<Real, 5>;

Real square(const Real &x) { return x * x; }
Real cube(const Real &x) { return x * x * x; }
Real sixth(const Real &x) { return square(cube(x)); }

Form product(const Form &a, int n, const Form &b, int m) {
    Form c{};
    for (int i = 0; i <= n; ++i)
        for (int j = 0; j <= m; ++j)
            c[i + j] += a[i] * b[j];
    return c;
}

// The cubic-quartic resultant, up to a fixed sign. Replace the last row
// of the padded Bézout matrix by R to remove the leading coefficient of T.
Real resultant(const Form &R, const Form &T) {
    Real matrix[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = i + 1; j <= 4; ++j) {
            Real term = R[i] * T[j] - R[j] * T[i];
            for (int l = i; l < j; ++l)
                matrix[l][i + j - 1 - l] += term;
        }
    }
    for (int i = 0; i < 4; ++i) matrix[3][i] = R[i];
    Real minor[2][6];
    for (int k = 0; k < 2; ++k) {
        int r = 2 * k, n = 0;
        for (int i = 0; i < 4; ++i)
            for (int j = i + 1; j < 4; ++j)
                minor[k][n++] = matrix[r][i] * matrix[r+1][j] - matrix[r][j] * matrix[r+1][i];
    }
    auto &a = minor[0];
    auto &b = minor[1];
    return a[0]*b[5] - a[1]*b[4] + a[2]*b[3] + a[3]*b[2] - a[4]*b[1] + a[5]*b[0];
}

// Physical coordinates are (x, y, w, ia, ib, it). The moving quartic is
// C = c Z⁴ + e Z² P² + h P⁴ + m Y³ Z + n Y³ P + j Y² P².
// Expand from (z, p, Y) in the two directions Z, P at fixed Y.
int sheet_sign(const double *point, int sheet) {
    const Real x = point[0], y = point[1], w = point[2];
    const Real a = point[3], b = point[4], t = point[5];
    const Real g = sixth(x) - sixth(t);
    if (g >= 0) return 0;
    const Real rho = sheet * sqrt(-g);
    const Real z = 2*g - cube(x)*y*a*b + 2*rho*cube(y), p = -2*rho, Y = p*w*w*y;
    const Real c = g, e = 2*g*sixth(a), h = g*(square(sixth(a)) + 4*sixth(b*w));
    const Real m = 8*c, n = 4*c*a*b*w, j = sixth(x)*square(a*b*w);
    const Real z2 = square(z), p2 = square(p), Y2 = square(Y), Y3 = Y2*Y;
    const Real u = c*square(z2) + e*z2*p2 + h*square(p2) + m*Y3*z + n*Y3*p + j*Y2*p2;
    const Form B{4*c*z2*z + 2*e*z*p2 + m*Y3, 2*e*z2*p + 4*h*p2*p + n*Y3 + 2*j*Y2*p};
    const Form K{6*c*z2 + e*p2, 4*e*z*p, e*z2 + 6*h*p2 + j*Y2};
    const Form J{4*c*z, 2*e*p, 2*e*z, 4*h*p};
    const Form P{c, 0, e, 0, h};
    Form D = product(B, 1, B, 1);
    for (int i = 0; i < 3; ++i) D[i] -= 4*u*K[i];
    Form R = product(B, 1, D, 2), T = product(K, 2, D, 2), BJ = product(B, 1, J, 3);
    for (int i = 0; i < 4; ++i) R[i] += 8*u*u*J[i];
    for (int i = 0; i < 5; ++i) T[i] += 2*u*BJ[i] + 16*u*u*P[i];
    // The normalizing denominator is u⁵ Y¹². The Y = 0 chart is drawn separately.
    if (Y == 0 || u == 0) return 0;
    return sgn(resultant(R, T)) * sgn(u);
}

extern "C" void evaluate(int size, const double *points, signed char *signs, int sheet, int bits) {
    mpf_set_default_prec(bits);
    #pragma omp parallel for schedule(dynamic, 128)
    for (int i = 0; i < size; ++i)
        signs[i] = sheet_sign(points + 6*i, sheet);
}
