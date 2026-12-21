# The Hesse cofactor in mixed quadratic coordinates

Put
\[
\begin{gathered}
u=X_0^2,\qquad v=X_2^2-2X_0^2,\qquad w=X_1^2+X_0^2,\\
U=u-w,\qquad V=v-w.
\end{gathered}
\]
The \(X\)-part of \(F\) is \(u^3+v^3+2w^3-3u\cdot v\cdot w\), so
\[
9D=U^2-U\cdot V+V^2,\qquad
F=9(U+V+3w)\cdot D+w^3+Y_0^6+2Y_1^6+3Y_2^6.
\]

The Jacobian determinant of \((u,v,w)\) in the \(X\) variables is \(-8X_0\cdot X_1\cdot X_2\). As in [cofactor transport](../../docs/02-explicit-constructions.md#21-cofactor-transport), this product clears the denominators from differentiating the square roots. Set \(h=X_0\cdot X_1\cdot X_2\cdot Y_1/27\). The target contains \(X_2^2=2u+v\) after removing the factors \(X_0\cdot X_1\cdot X_2\cdot Y_1\). This suggests combining the [two-variable cofactor calculation](../tie-offblock-ytype-d4-strict-rational/solution.md) in the two orders. In \((U,V)\) the corresponding directions combine as
\[
2(U-V,U)+(V,V-U)=(2U-V,U+V).
\]
To lift this direction while keeping \(w\) fixed, take
\[
(N_0,N_1,N_2)=\frac{h}{2}\cdot
\left(\frac{2U-V}{X_0},-\frac{2U-V}{X_1},\frac{5U-V}{X_2}\right),
\]
with the three \(Y\)-components zero. The divisions cancel in \(h\), giving polynomials of degree five. Differentiation yields
\[
N(U)=h\cdot(2U-V),\qquad N(V)=h\cdot(U+V),\qquad
\operatorname{div}N=3h.
\]
Hence \(N(D)=3h\cdot D\). Applying \(N\) to the factorization gives
\[
N(F)=27h\cdot(2U+V+3w)\cdot D=A\cdot D
\]
because \(2U+V+3w=2u+v=X_2^2\). This gives the zero quotient in [`Solution.lean`](Solution.lean). The nonzero quartic \(D\) omits \(Y_0\), in which \(F\) is monic, so the field \(N/D\) is defined at the generic point of \(F=0\).
