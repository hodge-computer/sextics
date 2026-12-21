# A cube plus a square

Put \(x=X_0,\ y=Y_0,\ z=Y_1\) and \(u=x^2,\ w=y^2\). Set \(L=u-2w\) and \(H=y\cdot(2u-3w)\). The part of \(F\) involving these three variables is \(L^3+z^6+H^2\). The identity
\[
L^3+z^6=4(L+z^2)\cdot D,\qquad
D=\tfrac14\cdot(L^2-L\cdot z^2+z^4)
\]
gives the quartic denominator. Take the three nonzero components of \(N\) to be
\[
\begin{aligned}
N_x&=z\cdot\bigl(5w\cdot(L-z^2)+2z^4\bigr)/56,\\
N_y&=x\cdot y\cdot z\cdot(L-z^2)/14,\\
N_z&=-x\cdot L\cdot(2u-w)/56.
\end{aligned}
\]
For \(v=N/D\), differentiation gives
\[
v(H)=\tfrac47\cdot x\cdot y\cdot z,\qquad
v(L^3+z^6)=-\tfrac97\cdot x\cdot w\cdot z\cdot L.
\]
Thus \(v(F)=x\cdot w\cdot z\cdot(8(2u-3w)-9L)/7=A\).

The logarithmic derivative \(N(D)/D\) and \(\operatorname{div}N\) both equal \(x\cdot z\cdot(2u-7w-2z^2)/28\). Hence the degree-one field has zero divergence and zero certificate quotient. The quartic is nonzero and omits \(X_1\), in which \(F\) is monic. [`Solution.lean`](Solution.lean) checks these identities after clearing denominators.
