# A multiplier from both triples

Use the [two-variable cofactor formula](../tie-offblock-ytype-d4-strict-rational/solution.md) with
\[
x=X_2,\qquad y=Y_2,\qquad R=Y_1^2,\qquad B=Y_0\cdot Y_1.
\]
Then \(F-x^6-y^6-x^2\cdot y^2\cdot R\) is independent of \(x,y\), as are \(R\) and \(B\). Put \(U=x^2+R/3,\ V=y^2+R/3\). The field has denominator \(D=U^2-U\cdot V+V^2\) and only two nonzero numerator components
\[
(N_x,N_y)=\frac{B}{6}\cdot\bigl(y\cdot(U-V),x\cdot U\bigr).
\]
Thus
\[
N(F)=B\cdot x^3\cdot y\cdot D=A\cdot D,\qquad
N(D)=\frac{B\cdot x\cdot y}{3}\cdot D=D\cdot\operatorname{div}N.
\]
The certificate in [`Solution.lean`](Solution.lean) has numerator of degree five and \(Q=0\). The quartic \(D\) contains \(x^4\) and is coprime to \(F\) since \(F\) is monic in \(X_0\) and \(D\) omits it.
