# A cyclotomic cofactor across blocks
Let \(L=X_1^2-2\cdot Y_1^2\). The denominator is
\[
D=L^2+L\cdot X_2^2+X_2^4.
\]
Over \(\mathbb Q(\omega)\), where \(\omega^2+\omega+1=0\), it factors as \((L-\omega\cdot X_2^2)\cdot (L-\omega^2\cdot X_2^2)\). Taking the product keeps the construction rational.

For \(A=X_0\cdot X_1\cdot X_2^3\cdot Y_1\), take
\[
N_1=\frac16\cdot X_0\cdot X_2^3\cdot Y_1,\qquad
N_2=\frac16\cdot X_0\cdot X_1\cdot Y_1\cdot (L+X_2^2),\qquad
N_4=\frac16\cdot X_0\cdot X_1\cdot X_2^3.
\]
The non-diagonal middle block is
\[
6\cdot X_1^6-15\cdot X_1^4\cdot Y_1^2+9\cdot X_1^2\cdot Y_1^4+Y_1^6.
\]
Its coefficients are compatible with the same quadratic quantity \(L\). Differentiating this block and the \(X_2^6\) term against the three components gives \(A\cdot D\); the remaining coordinates are untouched.

## Why the rational field works
Direct differentiation of the quartic yields \(N(D)=D\cdot\operatorname{div}N\). This cancels the denominator derivative in the divergence of \(N/D\), so the normalized equation is already the complete certificate. Each numerator has degree five, and the field has total degree one as required at \(q=1\).

The norm combines the conjugate factors into a rational quartic denominator. Both certificate equations must be checked after combining the fields: satisfying the derivative equation alone does not resolve the divergence condition.

## The retained numerator

In the fixed order \(X_0,X_1,X_2,Y_0,Y_1,Y_2\), the nonzero components are shown below; omitted components are zero. These are the literal rational tuple in [`witness.json`](witness.json), checked in [`Solution.lean`](Solution.lean).

\[
\begin{aligned}
N_{1}&=\frac{X_{0}\cdot X_{2}^{3}\cdot Y_{1}}{6}\\
N_{2}&=\frac{X_{0}\cdot X_{1}\cdot Y_{1}\cdot \left(X_{1}^{2} + X_{2}^{2} - 2\cdot Y_{1}^{2}\right)}{6}\\
N_{4}&=\frac{X_{0}\cdot X_{1}\cdot X_{2}^{3}}{6}
\end{aligned}
\]
