# A field that fixes one of the cubes

For a first quartic certificate, use the [Fermat pair](../fermat-pair-rational-d4-strict/solution.md) with \(x=X_2,\ y=X_0,\ B=X_1\cdot Y_1\). The two derivatives ignore the mixed sextic, and the denominator omits \(Y_0\), in which \(F\) is monic.

To obtain a field fixing \(X_0\), use a different pair of cubes. Put \(x=X_1,\ y=Y_1,\ z=X_2,\ L=x^2-2y^2,\ s=z^2\). The part of \(F\) involving these variables is
\[
7(x^2-y^2)^3+s^3-L^3,\qquad s^3-L^3=(s-L)\cdot D,\qquad D=s^2+s\cdot L+L^2.
\]
Take
\[
N=\tfrac16\cdot X_0\cdot\bigl(z^3\cdot(y\cdot\partial_x+x\cdot\partial_y)
+x\cdot y\cdot(L+s)\cdot\partial_z\bigr).
\]
This field kills \(x^2-y^2\). Writing \(B=X_0\cdot x\cdot y\cdot z/3\), we get \(N(L)=-B\cdot s\) and \(N(s)=B\cdot(L+s)\). Hence
\[
N(F)=3B\cdot s\cdot D=A\cdot D,\qquad
N(D)=B\cdot D=D\cdot\operatorname{div}N.
\]
Thus \(N/D\) has degree one and zero divergence, with certificate quotient zero. The nonzero quartic \(D\) omits \(X_0\), in which \(F\) is monic. [`Solution.lean`](Solution.lean) verifies this field.
