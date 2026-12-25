# Two weights in the sextic

Replace \(X_0,Y_0\) by \(R=X_0^2-Y_0^2,\ S=X_0^2+Y_0^2\). The Jacobian is \(J=8X_0\cdot Y_0\). Give \(R,S,X_2,Y_2\) weights \(2,-1,1,1\) and \(X_1,Y_1\) weight zero. Writing \(H,K\) for the binary sextics in \((X_1,Y_1),(X_2,Y_2)\) and \(c=101/103\), we obtain
\[
\begin{aligned}
D&=3R^3+K+c\cdot R^2\cdot(2X_2^2+Y_2^2)+c\cdot R\cdot(X_2^4+Y_2^4),\\
F-D&=2R\cdot S^2+H+c\cdot S^2\cdot(X_2^2+2Y_2^2)\\
&\quad+c\cdot S\cdot X_1^2\cdot(X_1\cdot X_2+Y_1\cdot Y_2).
\end{aligned}
\]
Every term in \(D\) has weight six, and every term in \(F-D\) has weight zero. Thus
\[
E=\frac16\cdot(2R\cdot\partial_R-S\cdot\partial_S+X_2\cdot\partial_{X_2}+Y_2\cdot\partial_{Y_2})
\]
satisfies \(E(F)=E(D)=D\).

Put \(b=X_1\cdot X_2^3/8\). Since \(E(b)=b/2\) and \(\operatorname{div}E=1/2\), we have \(\operatorname{div}(b\cdot E)=b\). The [cofactor transport](../../docs/04-explicit-constructions.md#41-cofactor-transport) of \(b\cdot E\) therefore satisfies
\[
N(F)=N(D)=J\cdot b\cdot D=A\cdot D,\qquad \operatorname{div}N=A.
\]

The term \(X_2^6\) makes \(D\) a nonzero sextic. It omits \(X_1\), in which \(F\) is monic, so \(\gcd(F,D)=1\). The numerator has degree seven and the quotient is zero, as checked by `witness` in [`Solution.lean`](Solution.lean).
