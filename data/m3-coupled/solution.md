# A conic hidden in quadratic coordinates
Set \(U=X_0^2-X_1^2\), \(W=X_2^2-Y_1^2\), \(r=Y_0\), \(s=Y_2\), and use \(x=X_1^2\), \(y=Y_1^2\) as active coordinates. With \(U,W,r,s\) fixed, the sextic becomes a quadratic polynomial
\[
f=a\cdot x^2+h\cdot x\cdot y+b\cdot y^2+c\cdot x+d\cdot y+e.
\]
Here \(a,b,h\) are homogeneous of degree two in the original grading, \(c,d\) have degree four, and \(e\) has degree six. Their values are determined by expanding the fixed sextic in the adapted coordinates. The target factors as \(16\cdot X_0\cdot X_1\cdot X_2\cdot Y_1\cdot (k\cdot x+m)\), with \(k=9/16\) and \(m=U/4-5\cdot r^2/16\).

## Solve a three-by-three problem
Seek an affine radial field \(w=(\rho\cdot x+p_1)\partial_x+(\rho\cdot y+p_2)\partial_y\). The identity
\[
w(f)-f\cdot\operatorname{div}w=k\cdot x+m
\]
reduces to
\[
\begin{pmatrix}2a&h&-c\\h&2\cdot b&-d\\c&d&-2\cdot e\end{pmatrix}
\begin{pmatrix}p_1\\p_2\\\rho\end{pmatrix}
=\begin{pmatrix}k\\0\\m\end{pmatrix}.
\]
Cramer's rule explains the denominator:
\[
D=-2\cdot\bigl((4\cdot a\cdot b-h^2)\cdot e-b\cdot c^2-a\cdot d^2+h\cdot c\cdot d\bigr).
\]
Its degree is ten. This is the determinant of the conic's coefficient problem, rather than an arbitrary high-degree guess.

## Transport and strictify
Piola transport through the quadratic coordinate map supplies the Jacobian density \(16\cdot X_0\cdot X_1\cdot X_2\cdot Y_1\), producing the required original-coordinate target. An Euler correction then removes the divergence: if \(V\) is the transported field, replace it by \(V-(\operatorname{div}V)\cdot E/6\), where \(E\) is the six-variable Euler field. The divergence has degree zero, so the correction kills it, and Euler's identity \(E(F)=6\cdot F\) preserves the certificate equation.

The resulting degree-eleven numerator is supplied in [`witness.json`](witness.json) and checked in [`Solution.lean`](Solution.lean). The result is one compatible target on the conic family; no denominator-minimality or general-even-sextic theorem is asserted.

## Checking tangency without expanding the product

Write \(E\) for the Euler field and \(M=r\cdot N-N_3\cdot E\), with \(r=Y_0\) and components numbered from zero. The identities \(X_0\cdot M_0=X_1\cdot M_1\) and \(X_2\cdot M_2=Y_1\cdot M_4\) give \(M(U)=M(W)=0\). Also \(M_3=M_5=0\). Hence \(M\) annihilates the conic determinant \(D\), which depends only on \(U,W,r,s\).

The degree-ten Euler identity now gives \(r\cdot N(D)=10\cdot N_3\cdot D\). Direct differentiation of the numerator gives \(r\cdot\operatorname{div}N=10\cdot N_3\). Subtracting after multiplication by \(D\) and cancelling the nonzero polynomial \(r\) proves \(D\cdot\operatorname{div}N=N(D)\) everywhere. This is the calculation in `div_zero` of [`Solution.lean`](Solution.lean).
