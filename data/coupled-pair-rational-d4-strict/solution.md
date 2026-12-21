# Deforming Fermat by a multiple of the denominator

Exchange \(X_1,Y_0\) in the [Fermat cofactor construction](../fermat-pair-rational-d4-strict/solution.md). Write \(x=X_0,\ y=Y_0,\ B=X_1\cdot X_2\). The quartic denominator and the only nonzero numerator components are
\[
D=x^4-x^2\cdot y^2+y^4,\qquad
(N_x,N_y)=\frac{B}{6}\cdot\bigl(y\cdot(x^2-y^2),x^3\bigr).
\]
For the Fermat sextic \(F_0\), we have
\[
N(F_0)=x^3\cdot y\cdot B\cdot D,\qquad
N(D)=D\cdot\operatorname{div}N=\frac13\cdot x\cdot y\cdot B\cdot D.
\]
Now \(F=F_0+D\cdot Y_1^2\). Since \(N(Y_1)=0\),
\[
N(F)=N(F_0)+Y_1^2\cdot N(D)
     =B\cdot x\cdot y\cdot\left(x^2+\frac13\cdot Y_1^2\right)\cdot D=A\cdot D.
\]
The unchanged divergence identity gives the zero quotient in [`Solution.lean`](Solution.lean). The numerator has degree five and the nonzero \(D\) is coprime to \(F\) since \(F\) is monic in \(X_1\) and \(D\) omits it.
