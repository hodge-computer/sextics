Could adding a second monomial make the [central holdout](../holdout/why.md) easier? On the same sextic, try
\[
 A=A_0+A_*,\qquad A_0=X_0^3\cdot Y_0^3,\qquad A_*=X_0^3\cdot Y_0\cdot Y_1^2.
\]
A Jacobian determinant or a contact construction might produce the sum more naturally than \(A_0\) alone. A certificate for the sum would still give one for \(A_0\).

Indeed, let \(\zeta\) be a primitive sixth root of unity. Let \(g\) fix the \(X_i\) and multiply \((Y_0,Y_1,Y_2)\) by \((\zeta^{-1},\zeta,\zeta^{-1})\) coordinatewise. This preserves \(F\). The residue of \(A_*\) has weight zero, since the monomial has weight \(1\) and the volume form has weight \(-1\). Thus the [cyclic quotient](../../docs/04-known-locus-and-frontier.md#a-cyclic-six-family-and-complementary-quotients) already gives divisor support for this summand. The residue of \(A_0\) has weight \(2\), so the same argument misses it.

To recover \(A_0\) from the sum, use the order-three symmetry \(h=g^4\). It fixes \(A_0\) and multiplies \(A_*\) by \(\zeta^4\). If \(v\) certifies \(A\), then
\[
 \frac13\cdot\sum_{j=0}^2 h^{-j}\cdot v(h^j\cdot Z)
\]
certifies \(A_0\). By the chain rule each transformed field certifies \(A_0+\zeta^{4j}\cdot A_*\), and \(1+\zeta^4+\zeta^8=0\).
