# Correcting a radial field

Write \(x=X_0,\ y=Y_1,\ t=X_1,\ B=Y_0\cdot Y_2\), so \(A=x^3\cdot y\cdot B\). Let \(E\) be the Euler field in \(t,X_2,Y_0,Y_2\), and put \(S=t^6+X_2^6+Y_0^6+Y_2^6\). Take
\[
\begin{aligned}
32D &= 27S+t^6,\\
64N &= 9A\cdot E+B\cdot
\bigl(-3t^2\cdot y^3\cdot\partial_x+x\cdot t^4\cdot\partial_y\bigr).
\end{aligned}
\]
The correction has zero divergence and kills \(D\). As \(E(A)=2A\) and \(E(D)=6D\), we get
\[
64\operatorname{div}N=54A,\qquad 64N(D)=54A\cdot D.
\]

For the other identity write \(F=S+H\) with \(H=x^6+y^6+x^2\cdot t^2\cdot y^2\). On \(H\) the correction contributes
\[
-18A\cdot x^2\cdot t^2\cdot y^2+2A\cdot t^6.
\]
The first term cancels \(9A\cdot E(H)\). Thus \(64N(F)=54A\cdot S+2A\cdot t^6=64A\cdot D\). This gives the certificate verified in [`Solution.lean`](Solution.lean), with numerator of degree seven and \(Q=0\). The sextic \(D\) is nonzero and independent of \(x\), in which \(F\) is monic.
