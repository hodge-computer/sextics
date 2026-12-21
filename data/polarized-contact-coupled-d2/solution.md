# A coupling preserved by both contact fields

In three variables set
\[
\begin{aligned}
r&=z_0^3+2z_0^2\cdot z_1+3z_0\cdot z_1^2+5z_1^3,\\
Q&=z_0^5+2z_0^4\cdot z_1+3z_0^3\cdot z_1^2+5z_0^2\cdot z_1^3+7z_0\cdot z_1^4+11z_1^5+z_2^5,\\
f&=r^2+z_2\cdot Q.
\end{aligned}
\]
The field \(W=(-r_{z_1},r_{z_0},0)\) has zero divergence and kills \(r\) and \(z_2\). Thus \(W(f)=z_2\cdot g\) for \(g=W(Q)\).

Put \(U=X+Y,\ V=X-Y\). In these coordinates the equation and target are
\[
F=f(U)+f(V)+1000003r(U)\cdot r(V),\qquad A=g(U)-g(V).
\]
Take \(D=U_2\cdot V_2\) and \(N(U)=V_2\cdot W(U),\ N(V)=-U_2\cdot W(V)\). Both fields kill the coupling, so
\[
N(F)=V_2\cdot U_2\cdot g(U)-U_2\cdot V_2\cdot g(V)=D\cdot A.
\]
Also \(N(D)=\operatorname{div}N=0\). Neither linear factor of \(D\) divides \(F\), as the monomials \(V_2^6,U_2^6\) show.

Returning to \(X,Y\) preserves divergence and gives the cubic numerator
\[
N(X)=\frac{V_2\cdot W(U)-U_2\cdot W(V)}2,\qquad
N(Y)=\frac{V_2\cdot W(U)+U_2\cdot W(V)}2.
\]
This is the zero-quotient certificate in [`witness.json`](witness.json), checked in [`Solution.lean`](Solution.lean).
