# Rotating the conic

Write \(z=(X_1,X_2,Y_1,Y_2)\) and put
\[
\begin{aligned}
U&=X_0^2+Y_0^2,\qquad V=X_0^2-Y_0^2,\qquad Q=\frac{101}{103}\cdot(X_1^2+Y_1^2),\\
D&=2X_1^6+3X_2^6+5Y_1^6+7Y_2^6,\qquad F=U\cdot(U^2+V^2+Q^2)+D.
\end{aligned}
\]
In the independent coordinates \((U,V,z)\), take \(B=X_1^2\) and define the field
\[
P(U)=0,\qquad P(V)=B\cdot Q^2/3,\qquad P(z)=-V\cdot B\cdot z/6.
\]
Since \(Q\) is quadratic in \(z\), we have \(P(Q)=-V\cdot B\cdot Q/3\). Hence \(P(V^2+Q^2)=0\) and \(P(F)=P(D)=-V\cdot B\cdot D\). The divergence is \(-(4+2)\cdot V\cdot B/6=-V\cdot B\), counting the four coordinates of \(z\) and the degree of \(B\).

For \(\Phi=(U,V,z)\) the Jacobian determinant is \(-8X_0\cdot Y_0\). By [cofactor transport](../../docs/02-explicit-constructions.md#21-cofactor-transport),
\[
N=\operatorname{adj}(d\Phi)\cdot P(\Phi),\qquad
N(F)=N(D)=A\cdot D,\qquad
\operatorname{div}N=A=8X_0\cdot Y_0\cdot V\cdot B.
\]
The sextic \(D\) is coprime to \(F\) since it is independent of \(X_0\) and the leading coefficient of \(F\) in \(X_0\) is \(2\). The degree-seven components in [`witness.json`](witness.json) give the strict certificate with zero quotient checked in [`Solution.lean`](Solution.lean).
