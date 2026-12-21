# A Hesse triangle with a quadratic parameter

Write \(x=X_0,\ y=X_1,\ B=X_2\cdot Y_1\) and
\[
R=\frac{13}{17}\cdot Y_0^2+\frac59\cdot Y_0\cdot Y_2+\frac7{11}\cdot Y_2^2.
\]
Set \(c=-R/3\). The [Hesse triangle](../hesse-triangle/solution.md) in \(x^2,y^2,c\) gives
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
This gives \(N(F)=N(D)=A\cdot D\), so the quotient is zero. The sextic \(D\) omits \(X_2\) and \(F\) is monic in \(X_2\), proving coprimality. The degree-seven components expand to [`witness.json`](witness.json), checked in [`Solution.lean`](Solution.lean).
