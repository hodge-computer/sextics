# Combining two fields over the same quartic

Put \(x=X_0,\ y=X_1,\ B=X_2\cdot Y_1,\ R=Y_0^2+Y_2^2\). The terms of \(F\) depending on \(x,y\) are \(x^6+y^6+x^2\cdot y^2\cdot R\). Set
\[
U=x^2+R/3,\qquad V=y^2+R/3,\qquad D=U^2-U\cdot V+V^2.
\]
The [cofactor calculation](../tie-offblock-ytype-d4-strict-rational/solution.md) works in either order of the pair. In the fixed order \(x,y\), the two numerators have components
\[
\begin{aligned}
M &=\frac{B}{6}\cdot\bigl(y\cdot(U-V),x\cdot U\bigr),\\
M'&=\frac{B}{6}\cdot\bigl(y\cdot V,x\cdot(V-U)\bigr)
\end{aligned}
\]
and zero components elsewhere. Their respective targets are \(B\cdot x^3\cdot y\) and \(B\cdot x\cdot y^3\). Since \(D\) is symmetric, arbitrary linear combinations use the same denominator. In particular, taking \(N=4M+5M'\) gives
\[
\begin{aligned}
N(F)&=B\cdot x\cdot y\cdot(4x^2+5y^2)\cdot D=A\cdot D,\\
N(D)&=3B\cdot x\cdot y\cdot D=D\cdot\operatorname{div}N.
\end{aligned}
\]
This is the degree-five numerator verified in [`Solution.lean`](Solution.lean) with \(Q=0\). The quartic \(D\) contains \(x^4\) and omits \(X_2\), in which \(F\) is monic. Thus it is nonzero and coprime to \(F\).
