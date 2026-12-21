# Scaling the cubic coordinate and two linear coordinates

Replace \(X_0,Y_0\) by
\[
C=X_0^2+X_0\cdot X_1+2X_1^2+X_2^2-2Y_0^2,\qquad
r=Y_0\cdot(C-X_1^2+Y_0^2/2).
\]
The Jacobian is \(J=\det\frac{\partial(C,r)}{\partial(X_0,Y_0)}\). In these coordinates
\[
\begin{aligned}
F&=C^3+C\cdot X_1^2\cdot X_2^2+X_1^6+X_2^6+4D,\\
D&=r^2+(Y_1^6+Y_1^4\cdot Y_2^2+Y_2^6)/4.
\end{aligned}
\]

The field
\[
w=\frac r2\cdot\partial_r+\frac{Y_1}6\cdot\partial_{Y_1}+\frac{Y_2}6\cdot\partial_{Y_2}
\]
sends \(D\) to \(D\) and fixes \(F-4D\). Its divergence is \(5/6\). For \(b=C\cdot Y_1/4\), we have \(w(b)=b/6\), so \(\operatorname{div}(b\cdot w)=b\).

[Cofactor transport](../../docs/02-explicit-constructions.md#21-cofactor-transport) of \(b\cdot w\) gives a numerator \(N\) with
\[
N(F)=4J\cdot b\cdot D=A\cdot D,\qquad N(D)=J\cdot b\cdot D=D\cdot\operatorname{div}N.
\]
The same calculation works for any \(b\) in the span of the eight products of \(C,X_1^2,X_1\cdot X_2,X_2^2\) with \(Y_1,Y_2\).

For coprimality, restrict to \((z,1,1,1,1,1)\). The resultant of \(F,D\) in \(z\) is \(9\). Since \(F\) retains degree six, every homogeneous factor of \(F\) retains its degree too. Thus \(D\) is a nonzero sextic coprime to \(F\). The numerator has degree seven and the quotient is zero, as verified by `witness` in [`Solution.lean`](Solution.lean).
