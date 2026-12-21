# The same contact conic in the second triple

Take \(x=X_2,\ y=Y_2,\ z=Y_1\). The equation is
\[
F=x^6+y^6+z^6+x^2\cdot y^2\cdot z^2+G(X_0,X_1,Y_0).
\]
Use the [contact conic](../f3-block-x0-quartic-strict/solution.md) in these three variables. With \(D=x^4-y^2\cdot z^2\), set
\[
6\cdot(N_x,N_y,N_z)=
\bigl(z\cdot(x^2\cdot z^2-y^4),\,2x\cdot y\cdot z^3,\,-2x^3\cdot y^2\bigr)
\]
and set the other components to zero. Since \(N(G)=0\), the same calculation gives
\[
N(F)=A\cdot D,\qquad
N(D)=\frac23\cdot x\cdot z^3\cdot D=D\cdot\operatorname{div}N.
\]
Thus the degree-five numerator and zero quotient in [`Solution.lean`](Solution.lean) work unchanged. The quartic \(D\) is nonzero and coprime to \(F\) because it omits \(X_0\), in which \(F\) is monic.
