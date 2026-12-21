# A Hesse triangle with a quadratic parameter

Write \(x=X_0,\ y=X_1,\ B=X_2\cdot Y_1\) and
\[
R=\frac{13}{17}\cdot Y_0^2+\frac59\cdot Y_0\cdot Y_2+\frac7{11}\cdot Y_2^2.
\]
For a quartic certificate, put \(U=x^2+R/3,\ V=y^2+R/3\). The [two-variable formula](../tie-offblock-ytype-d4-strict-rational/solution.md) gives
\[
v=\frac{B}{6(U^2-U\cdot V+V^2)}
\cdot\bigl(y\cdot(U-V)\cdot\partial_x+x\cdot U\cdot\partial_y\bigr).
\]
The mixed term in \(R\) makes no difference since neither derivative acts on it. The denominator omits \(X_2\), in which \(F\) is monic.

To arrange that \(F-D\) is independent of \(x,y\), use all three factors of the cubic instead of two. Set \(c=-R/3\). The [Hesse triangle](../hesse-triangle/solution.md) in \(x^2,y^2,c\) gives
\[
D=x^6+y^6+c^3-3x^2\cdot y^2\cdot c.
\]
The difference \(F-D\) is independent of \(x,y\). Define a field acting only on those two coordinates by
\[
N(x)=\frac{B\cdot y}{6}\cdot(x^4-y^2\cdot c),\qquad
N(y)=\frac{B\cdot x}{6}\cdot(x^2\cdot y^2-c^2).
\]
Since \(B,c\) are constant under both derivatives, \(\operatorname{div}N=B\cdot x^3\cdot y=A\). For the directional derivative use
\[
(x^4-y^2\cdot c)^2+(y^4-x^2\cdot c)\cdot(x^2\cdot y^2-c^2)=x^2\cdot D.
\]
This gives \(N(F)=N(D)=A\cdot D\), so the quotient is zero. No factor of \(D\) cancels. Indeed, \(D\) is monic in \(x\), and modulo \(x^4-y^2\cdot c\) we have
\[
D\cdot(y^6+c^3+2x^2\cdot y^2\cdot c)\equiv(y^6-c^3)^2.
\]
Any common factor of \(D\) and \(N(x)\) would therefore be independent of \(x\), hence constant.

The sextic \(D\) omits \(X_2\) and \(F\) is monic in \(X_2\), proving coprimality. The degree-seven components expand to [`witness.json`](witness.json), checked in [`Solution.lean`](Solution.lean).
