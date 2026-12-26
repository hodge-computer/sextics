# A field preserving the Hesse triangle

For a quartic solution, use the [two-variable formula](../tie-offblock-ytype-d4-strict-rational/solution.md) with \(x=Y_1,\ y=Y_0,\ R=-3Y_2^2,\ B=X_0\cdot Y_2\). Its denominator omits \(X_0\), in which \(F\) is monic. Since this field sends \(F\) to \(A\) and fixes the three \(X_i\) and \(Y_2\), it sends the triangle polynomial to \(A\) as well.

Replace \(Y_0,Y_1,Y_2\) by \(U=Y_0^2,\ V=Y_1^2,\ W=Y_2^2\), keeping the \(X_i\) fixed. In these coordinates
\[
F=C+D,\quad C=U^3+V^3+W^3-3U\cdot V\cdot W,\quad
D=\sum_i X_i^6+2W^3.
\]
The cyclic field \(R=W\cdot\partial_U+U\cdot\partial_V+V\cdot\partial_W\) satisfies \(R(C)=0\), \(R(W)=V\) and \(\operatorname{div}R=0\).

To scale the two terms of \(D\) equally, put
\[
w=\frac{X_0}{48}\cdot\left(V\cdot\sum_i X_i\cdot\partial_{X_i}+2W\cdot R\right).
\]
Then \(w(C)=0\) and \(w(D)=(X_0\cdot V/8)\cdot D\). The two summands contribute \(4X_0\cdot V/48\) and \(2X_0\cdot V/48\) to the divergence, giving \(\operatorname{div}w=X_0\cdot V/8\).

The squaring map has Jacobian \(8Y_0\cdot Y_1\cdot Y_2\). [Cofactor transport](../../docs/04-explicit-constructions.md#41-cofactor-transport) multiplies both derivatives and divergence by this factor. The resulting numerator \(N\) satisfies
\[
N(F)=N(D)=A\cdot D,\qquad \operatorname{div}N=A.
\]

The sextic \(D\) contains \(X_0^6\) and omits \(Y_0\), in which \(F\) is monic. Hence \(D\ne0\) and \(\gcd(F,D)=1\). The transported numerator has degree seven and the quotient is zero, as checked by `witness` in [`Solution.lean`](Solution.lean).
