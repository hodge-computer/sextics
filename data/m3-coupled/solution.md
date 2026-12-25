# A conic in quadratic coordinates

Use the coordinates
\[
\Phi=(U,W,r,s,x,y)=(X_0^2-X_1^2,X_2^2-Y_1^2,Y_0,Y_2,X_1^2,Y_1^2).
\]
Their Jacobian is \(\Delta=16X_0\cdot X_1\cdot X_2\cdot Y_1\). Holding \(U,W,r,s\) fixed gives \(F=f\circ\Phi\) with
\[
f=a\cdot x^2+h\cdot x\cdot y+b\cdot y^2+c\cdot x+d\cdot y+e,\qquad
A/\Delta=(9x+4U-5r^2)/16.
\]

Take \(w=(\rho\cdot x+p)\cdot\partial_x+(\rho\cdot y+q)\cdot\partial_y\) with \(p,q,\rho\) functions of the four fixed coordinates. Since \(\operatorname{div}w=2\rho\), the quadratic terms cancel in \(w(f)-f\cdot\operatorname{div}w\). Equating the remaining coefficients to those of \(A/\Delta\) gives
\[
\begin{pmatrix}2a&h&-c\\h&2b&-d\\c&d&-2e\end{pmatrix}
\cdot\begin{pmatrix}p\\q\\\rho\end{pmatrix}
=\frac1{16}\cdot\begin{pmatrix}9\\0\\4U-5r^2\end{pmatrix}.
\]
The determinant is the degree-ten denominator in [`witness.json`](witness.json).

By [cofactor transport](../../docs/04-explicit-constructions.md#41-cofactor-transport), \(V=\operatorname{adj}(d\Phi)\cdot(w\circ\Phi)\) satisfies
\[
V(F)=A+t\cdot F,\qquad \operatorname{div}V=t,\qquad t=2\Delta\cdot(\rho\circ\Phi).
\]
In the original grading \(\rho\) has degree \(-4\), so \(t\) has degree zero. The Euler field \(E\) therefore satisfies \(E(t)=0\). Since \(E(F)=6F\) and \(\operatorname{div}E=6\), the field \(V-(t/6)\cdot E\) has zero divergence and sends \(F\) to \(A\).

Clearing the determinant \(D\) gives a homogeneous numerator of degree eleven and quotient zero. On \((z,1,1,1,1,1)\), \(F\) retains degree six and the Euclidean algorithm gives \(\gcd(F,D)=1\) in \(\mathbb Q[z]\). Thus \(D\ne0\) and no common homogeneous factor is possible, since every factor of \(F\) retains its degree on this line. See `witness` and `div_zero` in [`Solution.lean`](Solution.lean).
