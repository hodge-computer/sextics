# A quadratic field on the cubic

Put \(r=X_0\cdot X_1\cdot X_2\) and let \(U,V,W\) be the cyclic rotations of \(X_0^3\cdot X_1^2\), starting with that monomial. The \(X\)-part \(f\) of \(F\) satisfies
\[
r^3\cdot f=Q=U^2\cdot W+V^2\cdot U+W^2\cdot V+2U\cdot V\cdot W.
\]
Take \(D=7Q-(U+V+W)^3\). In the three variables \(U,V,W\), the quadratic field
\[
\begin{aligned}
B_U&=U\cdot(2U-9V-7W)+3V^2+V\cdot W-2W^2,\\
B_V&=V\cdot(11U-4V+3W)+U^2+U\cdot W,\\
B_W&=W\cdot(6U-4V+2W)-3U^2-2U\cdot V+V^2
\end{aligned}
\]
satisfies, by expansion,
\[
B(Q)=3(U-V)\cdot D,\qquad B(D)=21(U-V)\cdot D,\qquad \operatorname{div}B=21(U-V).
\]

The coefficients of \(B\) are easier to explain in coordinates adapted to \(D\). Choose a real root \(a\) of \(a^3+3a^2-4a+1=0\), set \(b=2a^2+7a-3\), and let \(\ell_0,\ell_1,\ell_2\) be the cyclic rotations of \(U-a\cdot V-b\cdot W\). Reducing modulo the cubic gives
\[
\det\frac{\partial(\ell_0,\ell_1,\ell_2)}{\partial(U,V,W)}=-14a\cdot b,\qquad
\ell_0\cdot\ell_1\cdot\ell_2=-a\cdot b\cdot D.
\]
Since the cubic is irreducible over \(\mathbb Q\), \(a\cdot b\ne0\). Thus \(D=0\) is a triangle in the projective plane.

Write \(C=7(U-V)=\sum_i c_i\cdot\ell_i\) and \(S=\sum_i\ell_i=(1-a-b)\cdot(U+V+W)\). Evaluating \(C\) on the diagonal gives \(\sum_i c_i=0\). To preserve \(S\) and each side of the triangle, take
\[
B(\ell_i)=\ell_i\cdot(C-c_i\cdot S).
\]
Indeed \(B(S)=0\), and \(\partial_{\ell_i}(C-c_i\cdot S)=0\) gives \(\operatorname{div}B=3C\). The product rule gives \(B(D)=3C\cdot D\). Differentiating \(7Q=D+(U+V+W)^3\) now gives \(B(Q)=3(U-V)\cdot D\). Changing back to \(U,V,W\) and reducing modulo the cubic recovers the rational components above.

To lift \(B\), write \(E_i=X_i\cdot\partial_{X_i}\) and let \(L_U=5E_0+3E_1-E_2\), with \(L_V,L_W\) its cyclic rotations. Each \(L_T\) acts with weight \(21\) on \(T\) and weight \(7\) on the other two monomials and on \(r\). Take
\[
N=\frac{Y_0\cdot r^3}{42}\cdot
\sum_{T\in\{U,V,W\}}\frac{B_T}{T}\cdot L_T.
\]
Each \(T\) divides \(r^3\), so \(N\) is polynomial. The weights give \(L_T(f)=14T\cdot\partial_T Q/r^3\), hence \(N(F)=Y_0\cdot B(Q)/3=A\cdot D\).

For the divergence, use \(\operatorname{div}L_T=7\) and \(L_T(D)=21D+14T\cdot\partial_T D\). The product rule gives
\[
D\cdot\operatorname{div}N-N(D)
=\frac{Y_0\cdot r^3}{3}\cdot(D\cdot\operatorname{div}B-B(D))=0.
\]
Rotating the \(X_i\) and varying the linear factor in \(Y\) gives the six-dimensional span of \((U-V)\cdot Y_i\) and \((V-W)\cdot Y_i\) for \(i=0,1,2\).

Here \(D\) and \(N\) have degrees fifteen and sixteen, and the quotient is zero. We have \(D(1,1,1)=8\) in the \(X\)-variables. Any common factor would depend only on \(X\) and would divide the coefficient \(1\) of \(Y_0^5\cdot Y_1\) in \(F\). This gives the certificate checked by `witness` in [`Solution.lean`](Solution.lean).
