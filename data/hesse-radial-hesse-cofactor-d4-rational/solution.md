# A binary sextic left fixed by the field

In the [two-variable cofactor formula](../tie-offblock-ytype-d4-strict-rational/solution.md), take
\[
x=X_2,\qquad y=X_0,\qquad R=Y_2^2,\qquad B=X_1\cdot Y_1.
\]
All terms of \(F\) outside \(x^6+y^6+x^2\cdot y^2\cdot R\) are independent of \(x,y\), including the entire binary sextic in \(X_1,Y_1\).

Put \(U=x^2+R/3,\ V=y^2+R/3\). Use the quartic \(D=U^2-U\cdot V+V^2\) and just two degree-five components
\[
(N_x,N_y)=\frac{B}{6}\cdot\bigl(y\cdot(U-V),x\cdot U\bigr).
\]
The cofactor identities give
\[
N(F)=B\cdot x^3\cdot y\cdot D=A\cdot D,\qquad
N(D)=\frac{B\cdot x\cdot y}{3}\cdot D=D\cdot\operatorname{div}N.
\]
These are the identities for \(Q=0\) verified in [`Solution.lean`](Solution.lean). The \(x^4\) term makes \(D\) nonzero. It omits \(Y_0\), in which \(F\) is monic, so \(D\) and \(F\) are coprime.
