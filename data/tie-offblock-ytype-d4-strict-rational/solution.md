# A quartic cofactor in two variables

The [previous field](../tie-singleton-3odd-strict/solution.md) already gives a sextic denominator. It scales \(X_1,X_2,Y_0,Y_2\) equally, so it annihilates
\[
\frac{B}{Y_0\cdot Y_2}
\]
for any homogeneous quadratic \(B\) in those four variables. Multiplying the field by this ratio therefore preserves zero divergence. Every numerator component contains \(Y_0\cdot Y_2\), so the denominator stays unchanged and the new target is \(X_0^3\cdot Y_1\cdot B\). Take \(B=Y_0^2\).

A quartic denominator suffices for both examples.

Write \(x=X_0,\ y=Y_1,\ R=X_1^2,\ B=Y_0^2\). Then
\[
F=x^6+y^6+x^2\cdot y^2\cdot R+G,\qquad A=B\cdot x^3\cdot y.
\]
The calculation uses only that \(R,B,G\) are independent of \(x,y\). Put
\[
w=-R/3,\qquad U=x^2-w,\qquad V=y^2-w,\qquad
D_0=U^2-U\cdot V+V^2.
\]
The Hesse factorization gives
\[
F=(U+V+3w)\cdot D_0-w^3+G.
\]

Choose a numerator \(M\) with only two nonzero components
\[
M_x=\frac{B}{6}\cdot y\cdot(U-V),\qquad
M_y=\frac{B}{6}\cdot x\cdot U.
\]
With \(h=B\cdot x\cdot y/3\), direct differentiation gives
\[
M(U)=h\cdot(U-V),\qquad M(V)=h\cdot U,\qquad
\operatorname{div}M=h.
\]
Consequently \(M(D_0)=h\cdot D_0\), and the factorization gives
\[
M(F)=h\cdot(2U-V+U+V+3w)\cdot D_0
    =A\cdot D_0.
\]
Thus \(M/D_0\) has zero divergence and sends \(F\) to \(A\).

Taking \(B=Y_0\cdot Y_2\) gives the earlier target as well.

To clear fractions, the certificate in [`witness.json`](witness.json) uses \(N=18M,\ D=18D_0\), with quotient \(Q=0\). Their degrees are five and four, as verified in [`Solution.lean`](Solution.lean). The quartic has \(x^4\)-coefficient \(18\) and omits \(X_2\), in which \(F\) is monic, proving coprimality.
