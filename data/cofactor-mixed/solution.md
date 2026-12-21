# Scaling the cubic coordinate and \(X_2\)

Use the coordinates
\[
C=X_0^2+X_0\cdot X_1+2X_1^2-2Y_0^2+Y_1^2+Y_2^2,\qquad
r=Y_0\cdot(C-X_1^2+Y_0^2/2)
\]
in place of \(X_0,Y_0\), with Jacobian \(J=\det\frac{\partial(C,r)}{\partial(X_0,Y_0)}\). Expanding gives
\[
F=C^3+C\cdot X_1^2\cdot Y_1^2+X_1^6+Y_1^6+Y_2^6+D,\qquad D=4r^2+X_2^6.
\]

In these coordinates \(w=(r/2)\cdot\partial_r+(X_2/6)\cdot\partial_{X_2}\) fixes \(F-D\) and satisfies \(w(D)=D\). Its divergence is \(2/3\), so the multiplier \(b=X_2^2\cdot Y_1\) supplies the missing third through \(w(b)=b/3\). Thus \(\operatorname{div}(b\cdot w)=b\).

[Cofactor transport](../../docs/02-explicit-constructions.md#21-cofactor-transport) of \(b\cdot w\) gives
\[
N(F)=N(D)=J\cdot b\cdot D=A\cdot D,\qquad \operatorname{div}N=J\cdot b=A.
\]
The dependence of \(C,r\) on \(Y_1,Y_2\) introduces no further terms because \(N\) fixes both variables.

On the line \((z,1,1,1,1,1)\), the resultant of \(F,D\) in \(z\) is \(506944\). Every homogeneous factor of \(F\) retains its degree there because \(F\) is monic in \(X_0\). Hence \(D\) is a nonzero sextic coprime to \(F\). The numerator has degree seven and the quotient is zero, as verified by `witness` in [`Solution.lean`](Solution.lean).
